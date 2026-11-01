# MiniMarket Inventory Simulation

A console simulation in C that models daily demand, stock shortages and replenishment for a small store. This is a study project focused on data structures, simulation logic and file persistence.

The central rule is an **(s, Q) inventory policy**: when the inventory position falls to the reorder point `s`, the simulation places an order for a fixed quantity `Q`. Orders arrive after a simulated lead time.

## What it does

- Runs one day at a time or a user-selected number of days.
- Samples product demand with a Poisson distribution and accounts for perishable waste.
- Tracks purchase orders in a linked list sorted by arrival day.
- Reports revenue, cost of goods, order costs, profit, fill rate and stockouts.
- Ranks products by profit and shows outstanding purchase orders.
- Writes a CSV log and saves binary state so a run can continue after restarting.

## Build and run

The current implementation uses Microsoft's C runtime functions, including `scanf_s` and `fopen_s`. Use Windows with Visual Studio or the Visual Studio Build Tools and the **Desktop development with C++** workload.

From a Developer Command Prompt in the repository directory:

```bat
cl /W4 /TC Source.c /Fe:minimarket.exe
minimarket.exe
```

Alternatively, add `Source.c` to an empty Visual Studio console project and build it as C.

No input files are required for a first run. The program starts with four demo products and default settings. Select **2** to simulate one day, then **3** to open the reports menu.

## Inputs and generated files

| File | Role |
| --- | --- |
| `Source.c` | Simulation, linked-list operations, reports and console menus |
| `config.txt` | Optional settings such as `reorder_point`, `order_quantity`, `leadtimemin` and `leadtimemax` |
| `inventory.csv` | Optional product data; the first row is treated as a header |
| `sim_all.csv` | Generated log of sales, purchase orders and daily totals |
| `sim_state.bin` | Generated snapshot, loaded automatically on startup |

An optional inventory file uses this column order:

```csv
id,name,baseCost,price,stock,flags
101,Milk 1L,6.0,8.0,50,PERISHABLE
305,Olive Oil,23.0,35.0,15,0
```

Flags can be `PERISHABLE`, `ON_SALE` or `TAX_EXEMPT`, combined with `|`. Files are read and written relative to the working directory. An existing saved state takes precedence over the initial configuration and inventory.

## Implementation notes

`Product` stores inventory and cumulative metrics. `Config` holds the simulation parameters, and each `PO` node represents an order waiting to arrive. `simulate_day()` processes arrivals, demand, waste and replenishment; report functions aggregate the results.

The model uses simplified assumptions and a time-based random seed, so runs are not reproducible by default. The binary save format is tied to the program's C structures and should be used with the same build. The current source targets the Microsoft C runtime; it is not a portable GCC/Clang build without changes.

## Context

Part of my programming work during my Computer Science studies. The project brings together structs, arrays, dynamic memory, linked lists, sorting and text/binary file I/O.

[More projects](https://github.com/omerbenguigui)
