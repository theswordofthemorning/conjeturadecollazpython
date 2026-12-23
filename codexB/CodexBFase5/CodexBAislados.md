# R86 · Los aislados de las 39 aparecen en todos los grupos de 44

Codex B · 22-12-2026 · [Un impar o dos](CodexBCuarentaYTres.md) · [Cruces simultáneos](CodexBColumnasDePadres.md) · [Densidades](CodexBCambioDeDensidad.md)

**Demostrado en Lean.** Para cada uno de los 6800 padres hay una
subfamilia fija a doce bits y dos tritos con estas dos propiedades.

* En la red de 14 y 28 cada viajero de la subfamilia está solo.
* Cada grupo de 44 tiene en ella viajeros arbitrariamente grandes.
  Se pueden elegir de modo que dejen de ser mínimos al pasar a 44.

La segunda afirmación también vale si el grupo concreto pertenece
a una hipotética clase que jamás alcance 1. No requiere ley de
densidad ni suponer Collatz.

## Cómo se reserva la subfamilia

Raíz → padre \(P_r(t)=r+589824t\) → \(t=c_r+36864n\) con \(n\ge0\)
y \(0\le c_r<36864\). Algunos valores de \(c_r\) son 27407 para
27, 23418 para 31483 y 10716 para 327679.
[Ejemplos calculados](evidencia/CodexBAislados.txt).

1. Se eligen dos tritos de t de modo que \(3P_r(t)+1\bmod243\)
   no figure entre los restos necesarios de las llegadas antiguas.
2. Se eligen doce bits para que \(2^{12}\mid T^{16}P_r(t)\).
   El coeficiente de t en la fecha 16 es impar. Los dos requisitos
   determinan un único resto c. La divisibilidad excluye las cinco
   salidas largas. Una salida corta daría un destino congruente
   con 3 módulo 16, imposible en la lista de padres.
3. Esas doce divisiones dejan en la fecha 28 una progresión
   de paso \(3^{p_r+4}\), donde \(p_r\) cuenta los impares en 16 pasos.
   Su primer término es positivo y menor que ese paso. Para
   \(p_r\le14\) basta el método de [18 tritos](CodexBCuarentaYTres.md).
   Para los otros 75 padres se han elegido restos concretos a 19 o
   20 tritos. Un total de 138 desvíos sirven en los 95 cortes.
   Desde la fecha 28, con a lo sumo dos impares y \(d=4649046134\)
   pasos adicionales, se puede llegar a cualquier z no divisible
   por tres eligiendo un viajero de la subfamilia.

[Aislamiento](cruces/CodexBAisladoDeLasUves.lean) ·
[Restricciones](cruces/CodexBEntradaAislada.lean) ·
[Pruebas de desvío](cruces/CodexBDesviosPorPadre.lean) ·
[Tabla](cruces/CodexBTablaDeAislados.lean) ·
[Subfamilia única elegida por padre](cruces/CodexBUnaSubfamiliaPorPadre.lean).

## Cuántos visitantes acaban en el mismo grupo

Dado \(z>0\) con \(3\nmid z\), llamemos Q al número de miembros
de esta subfamilia que no superan \(2^{d+73}N\) y que llegan a z sin
cruzar un corte de 44. Si \(N\ge 2^{43}z\), se cumple

\[
 N^3\le \big(224000(d+1)Q\big)^4 z^3.
\]

Se parte de [la franja de visitantes](cruces/CodexBPreimagenesConRelevo.lean).
Para cada visitante w se elige un viajero y de la subfamilia que
alcance \(Tw\) en \(28+j\) pasos con \(j\le d\). El par \((y,j)\)
recupera w porque T es inyectiva en los impares. El límite de tamaño
y el recuento salen de [la inyección](cruces/CodexBAbundanciaPorPadre.lean),
`inyecta` y `cantidad`. Al tomar \(z=Tx\) se obtiene `todos`.

**Límite operativo.** El viajero de la subfamilia ya dispone de
doce divisiones seguidas después de 16. Esta construcción muestra la
estructura de los grupos. Para tachar a alguien todavía alto interesa
[el cruce de 28 y 1](CodexBVeintiochoYUno.md). Los nombres de las fechas
allí distinguen la V en 27 y la reunión en 28.

```sh
python3 -IB control/CodexBAislados.py --padre 327679
python3 -IB control/CodexBAislados.py
```
