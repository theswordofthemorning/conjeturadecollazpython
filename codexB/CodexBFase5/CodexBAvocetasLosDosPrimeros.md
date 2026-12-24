# Avocetas · Dos primeros índices distinguen el tipo del menor fallo

Codex B · R1473–1483 · [Último cierre](CodexBAvocetasMayorCierre.md)
· [Recintos](CodexBAvocetasPrimerasVisitas.md) · [Datos](CodexBAvocetasCensoDeCierres.md).

En el atajo \(T\) sobre positivos, el mapa de extremo \(L\) y fecha
\(d\) contiene \(T^j x\) para \(1\le x\le L,\ 0\le j<d\). Es
completo cuando ya contiene todas sus visitas futuras. Definimos
\[
 V_d(n) \iff \forall x<n,\ \forall k\le d,\ T^k x\ne T^d n,
 \qquad
 G_d(n) \iff \forall x<n,\ \forall k\ge0,\ T^k x\ne T^d n .
\]
En \(G\) el socio menor tiene plazo ilimitado para alcanzar ese
destino concreto. Se llama `Solo` en Lean. No se exige que las
trayectorias sigan disjuntas después de la fecha \(d\) de \(n\).

Para \(d\ge1\) se calculan tres enteros
\[
 F_d=\min\{n>1:V_d(n)\},\quad
 P_d=\min\{L\ge2:S_L(d)\text{ incompleto}\},\quad
 J_d=\max\{L\ge0:S_L(d)\text{ completo}\}.
\]
Son no decrecientes y \(2<F_d\le P_d\le J_d+1\).
Todos se deciden por búsqueda finita. El techo de [R1467](cruces/CodexBAvocetasLaColumnaQueImpideCerrar.lean) es
\(J_d\le2^d-2\) para \(d\ge4\). No se confunde \(F_d\) con el
[primer índice de pendientes](CodexBAvocetasPrimerIndice.md).

## El rival puede llegar tan tarde como quiera

**El primer \(n>1\) que satisface \(G_d\) es también \(F_d\).**
En efecto, para todo \(2\le L<F_d\), cada \(n\) entre 2 y \(L\)
tiene un socio menor en el plazo. Por inducción todos llegan al uno.
Además \(S_L(d)\) es completo. No puede contribuir novedad un origen
mayor que uno que ya tiene socio, y el uno tiene su primer paso dentro
del intervalo. Si algún \(x<F_d\) alcanza \(T^d F_d\), ese valor ya
figura en \(S_{F_d-1}(d)\), contradicción ([R1473](cruces/CodexBAvocetasSiLosAnterioresYaTienenSocio.lean), [R1474](cruces/CodexBAvocetasElPrimerGanadorMayorQueUno.lean)).
El límite \(d>0\) importa. En cero el 2 gana en plazo, pero el 1
llega al 2 en un paso.

De hecho, para todo \(j\ge d\),
\[
 F_j>F_d\quad\Longleftrightarrow\quad
 T^j F_d\in S_{F_d-1}(d).
\]
[R1481](cruces/CodexBAvocetasElDestinoQueDecideElSalto.lean) lo decide mediante la pertenencia de un valor al **mismo mapa
finito** durante toda la espera. Si el trayecto escapa, no se conoce
una fecha para concluir que esa pertenencia jamás ocurrirá.

## Las tres posibilidades

| Comportamiento | Consecuencia y recíproca |
|---|---|
| \(F_d\) crece sin cota | Collatz es cierta. En ese caso \(F_d=P_d\) en todas las fechas positivas. |
| Alguna vez \(F_d<P_d\) | El menor contraejemplo existe y termina repitiendo. Desde esa fecha \(F\) queda fijo y la separación persiste. |
| \(F_d=P_d\) en todas las fechas positivas y \(F\) termina fijo | El menor contraejemplo se fuga. Al final \(F_d=P_d=J_d+1\) coincide con ese origen. |

[R1475](cruces/CodexBAvocetasElPrimerGanadorYElPrimerFallo.lean) demuestra que \(F\) se estabiliza exactamente en el menor
contraejemplo, si lo hay. Si queda fijo, ese entero gana a todo
plazo y todos los anteriores llegan al uno. Recíprocamente la
primera derrota de cada origen anterior llega en una fecha finita.

Por [R1476](cruces/CodexBAvocetasElPrimerMapaQueNoCierra.lean) y [R1477](cruces/CodexBAvocetasLaRepeticionQueSeparaLosDosIndices.lean), la separación \(F_d<P_d\) equivale a que el
mapa de extremo \(F_d\) esté completo. También equivale a que
la trayectoria de \(F_d\) haya repetido en el plazo \(d\).
En efecto, su destino no está en el mapa de los anteriores y la
única forma de haberlo visto antes es una visita propia.
[R1478](cruces/CodexBAvocetasSiSeSeparanElFalloEsDefinitivo.lean) y [R1479](cruces/CodexBAvocetasLaSeparacionReconoceElPrimerCiclo.lean) prueban la segunda fila. Se certifica la cuenca de un
ciclo distinto del habitual, incluso si el mínimo está fuera del
ciclo. La existencia de un ciclo **posterior a una fuga menor**
no obligaría por sí sola a una separación.

[R1480](cruces/CodexBAvocetasSiElPrimerFalloSeFuga.lean) da la tercera fila. Una fuga desde \(n\) impone \(J_d<n\).
Al quedar \(F_d=n\) no hay espacio para ninguna desigualdad
estricta entre \(F_d,P_d,J_d+1\). Por [R1482](cruces/CodexBAvocetasLosDosExtremosSinFuga.lean) y [R1483](cruces/CodexBAvocetasLaAlternativaDeLosDosPrimeros.lean),
\(P_d\to\infty\) equivale a la ausencia de fugas. Si eso se prueba,
basta además \(F_d=P_d\) a fechas sin cota para concluir Collatz.

**Límite lógico.** Un solo corte con separación resolvería la cuestión
en sentido negativo. La coincidencia durante cualquier número finito
de cortes no excluye una separación futura ni un estancamiento común.
