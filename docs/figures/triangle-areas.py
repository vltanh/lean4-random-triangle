"""Draw the README figure with NumPy and Matplotlib."""

from itertools import combinations, product
from pathlib import Path

import matplotlib
import numpy as np

matplotlib.use("Agg")

from matplotlib import pyplot as plt
from matplotlib.colors import to_rgba
from matplotlib.patches import Polygon
from matplotlib.ticker import NullLocator, StrMethodFormatter


def triangle_areas(triangles):
    a, b, c = np.moveaxis(triangles, 1, 0)
    return np.linalg.norm(np.cross(b - a, c - a), axis=1) / 2


def draw_sample(ax, vertices, edges, triangle, color, label):
    azimuth, elevation = np.deg2rad((-55, 26))
    projection = np.array([
        [-np.sin(azimuth), np.cos(azimuth), 0],
        [
            -np.sin(elevation) * np.cos(azimuth),
            -np.sin(elevation) * np.sin(azimuth),
            np.cos(elevation),
        ],
    ]).T
    outline = vertices @ projection
    center = (outline.min(axis=0) + outline.max(axis=0)) / 2
    for edge in edges:
        ax.plot(*(outline[list(edge)] - center).T, color="#8192a4", linewidth=1.1)

    points = triangle @ projection - center
    ax.add_patch(Polygon(points, facecolor=to_rgba(color, 0.26), edgecolor=color,
                         linewidth=2.1, zorder=3))
    ax.scatter(*points.T, color=color, s=44, edgecolors="white", linewidths=0.8,
               zorder=4)
    ax.set(xlim=(-1.15, 1.15), ylim=(-1.05, 1.05), aspect="equal")
    ax.set_axis_off()
    ax.text(0.5, 0, label, transform=ax.transAxes, ha="center", va="top",
            color=color, fontweight="bold")


def main():
    rng = np.random.default_rng(20251208)
    sample_count = 100_000
    cube_vertices = np.array(list(product((0.0, 1.0), repeat=3)))
    cube_edges = [(i, j) for i, j in combinations(range(8), 2)
                  if np.count_nonzero(cube_vertices[i] != cube_vertices[j]) == 1]
    cube_triangles = rng.random((sample_count, 3, 3))

    tetra_scale = (6 * np.sqrt(2)) ** (1 / 3)
    tetra_vertices = tetra_scale * np.array([
        [0, 0, 0],
        [1, 0, 0],
        [0.5, np.sqrt(3) / 2, 0],
        [0.5, np.sqrt(3) / 6, np.sqrt(2 / 3)],
    ])
    # Uniform barycentric coordinates give uniform volume in a tetrahedron.
    weights = rng.dirichlet(np.ones(4), size=(sample_count, 3))
    tetra_triangles = weights @ tetra_vertices

    # The certified values are in docs/results.md. Rescale the unit-edge
    # tetrahedron's area by the square of its edge length at volume one.
    cube_mean = 0.15107602713237776
    tetra_mean = 0.04302122517960471 * tetra_scale**2

    plt.rcParams.update({
        "font.size": 12,
        "text.color": "#192737",
        "axes.labelcolor": "#344759",
        "xtick.color": "#344759",
        "ytick.color": "#344759",
    })
    fig = plt.figure(figsize=(11.5, 3.8), facecolor="#f5f8fb")
    cube_ax = fig.add_axes((0.025, 0.20, 0.19, 0.60))
    tetra_ax = fig.add_axes((0.208, 0.20, 0.19, 0.60))
    graph = fig.add_axes((0.51, 0.22, 0.405, 0.58), facecolor="none")
    fig.text(0.212, 0.90, "Pick three points and join them",
             ha="center", fontsize=14, fontweight="bold")
    fig.text(0.713, 0.90, "Repeat and keep a running average",
             ha="center", fontsize=14, fontweight="bold")

    trials = np.arange(1, sample_count + 1)
    displayed = np.unique(np.geomspace(100, sample_count, 1100).round().astype(int))
    for ax, vertices, edges, triangles, mean, color, label in [
        (cube_ax, cube_vertices, cube_edges, cube_triangles, cube_mean, "#23639e", "Cube"),
        (tetra_ax, tetra_vertices, combinations(range(4), 2), tetra_triangles,
         tetra_mean, "#a24c0d", "Regular tetrahedron"),
    ]:
        draw_sample(ax, vertices, edges, triangles[0], color, label)
        running_average = np.cumsum(triangle_areas(triangles)) / trials
        graph.plot(displayed, running_average[displayed - 1], color=color, linewidth=1.75)
        graph.axhline(mean, color=color, linestyle=":", linewidth=1.6)
        graph.annotate(f"{mean:.5f}", (1, mean), xycoords=("axes fraction", "data"),
                       xytext=(7, 0), textcoords="offset points", va="center", color=color)

    graph.set(xscale="log", xlim=(100, sample_count),
              xlabel="Triangles sampled", ylabel="Average area (square units)")
    graph.set_xticks([100, 1000, 10_000, sample_count])
    graph.xaxis.set_major_formatter(StrMethodFormatter("{x:,.0f}"))
    graph.xaxis.set_minor_locator(NullLocator())
    graph.spines[["top", "right"]].set_visible(False)
    graph.spines[["bottom", "left"]].set_color("#a2b0bf")
    graph.grid(axis="y", color="#d7e0e9", linewidth=0.8)
    graph.set_axisbelow(True)
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=160)


if __name__ == "__main__":
    main()
