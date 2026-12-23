import VersoManual
import FVM.Core
import FVM.Libraries.Memory.Binding

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The repository wraps Lean at 100 columns; Verso warns from 60 by default.
set_option verso.code.warnLineLength 100

#doc (Manual) "Receptive reads" =>
%%%
tag := "bindings-receptive-reads"
%%%

DRF-SC for programs knows a program by the label functions of its graphs, a
{name}`FVM.Memory.Binding.GraphProg`. Its proof starts from a racy graph of the program and builds a
racy sequentially consistent graph, so the program must contain the labels of the graphs the proof
builds. The first property it asks is that the labels of a
{ref "graphs-and-models-closed-prefixes-and-the-construction"}[closed prefix] of one of its graphs
are again the program's: a closed prefix keeps, with each event, the events before it in program
order (synchronising spawns and joins included) and the write it reads from, as a run stopped
earlier does. It may also drop an unordered spawn and keep the events of the thread it starts,
which no run stopped earlier does
({ref "graphs-and-models-program-order-across-threads"}[Program order across threads]), so the
labels of a program with unordered spawns include those too.

The second property is about values. The proof may take a thread's last event, a read, and let it
read another write, and so possibly return another value: in a graph where thread `2` last reads
`x = 0` while thread `1` writes `x := 1` unordered with it, the proof may need the graph where that
read returns `1`. The program must contain those labels too. A read that the program lets return
any value as the last event of a thread that no event joins is _receptive_, and a program is
receptive at a set of reads when each of them is ({name}`FVM.Memory.Binding.Receptive`).

Which reads are receptive is the language's. A thread that issues a plain read takes whatever the
memory answers, and when the read is the thread's last event nothing in the run depends on the
value; a plain read is receptive in every language. An atomic read need not be: it may be the read
of a compare-and-swap, whose event is a read when the comparison fails and an update when it
succeeds, so with another value it is another kind of event. An instruction set, on the other
hand, may count every access mode as atomic while all its reads take what the memory answers.

So a program names its receptive reads by a predicate on labels,
{name FVM.Memory.Binding.GraphProg.rcv}`rcv`, by default the plain reads, and its second property is
to be receptive at the reads {name FVM.Memory.Binding.GraphProg.rcv}`rcv` selects
({name FVM.Memory.Binding.GraphProg.recv}`recv`). The plain reads are always among them
({name FVM.Memory.Binding.GraphProg.plain_rcv}`plain_rcv`, proved by default): RC11's DRF-SC theorem
for programs ({name}`FVM.Memory.Binding.drf_scA`) gives only plain reads another value, and asking
it of every program lets that theorem apply to any program with no further hypothesis. That the
program's runs are receptive at the reads selected, plain ones included, is still the language's
proof of {name FVM.Memory.Binding.GraphProg.recv}`recv`. A language whose reads all take what the
memory answers widens {name FVM.Memory.Binding.GraphProg.rcv}`rcv` to every read; a proof that gives
other reads another value asks for them through it.

The theorem with locks ({name}`FVM.Memory.Binding.drf_sc_lockProg`) gives more reads another value,
and takes its programs in a form of their own, {name}`FVM.Memory.Binding.LockProg`: label functions
closed under closed prefixes, the first property, and receptive at every last read that does not
acquire, with no {name FVM.Memory.Binding.GraphProg.rcv}`rcv` to choose. Under SC or lock modes
({ref "bindings-drf-sc"}[DRF-SC]) these are the plain reads and the relaxed or releasing reads of
ordered locations, such as a lock word, which its proof may give another value; that the program's
reads of those kinds are receptive is a hypothesis the language proves.
