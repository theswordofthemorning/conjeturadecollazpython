# R75 · El mínimo de padres que tienen que llegar a 45

Codex B · 22-12-2026 · [Umbral](CodexBUmbralExacto.md) · [Qué puntos lo necesitan](CodexBCortesCriticos.md)

**Demostrado en Lean.** Dieciocho padres bastan y hacen falta para
autorizar la fecha 45 en una red exacta con plazo máximo 45. La
cota inferior admite una lista de fechas diferente para cada viajero,
con huecos, sin periodicidad y sin restricción de cálculo. No obliga
a elegir siempre los mismos dieciocho.

Raíz → W, los 6800 padres \(P_r(t)=r+589824t\) → una subfamilia a
28 bits y cero tritos en cada uno de los 18 padres elegidos. Pueden
usarse las fechas 0 a 44 de todos los viajeros y sólo esas subfamilias
a 45. Usamos \(T(x)=x/2\) en los pares y \(T(x)=(3x+1)/2\) en los
impares. Dos viajeros se enlazan si coinciden en alguna pareja de
fechas autorizadas, una por extremo. Exactitud significa que las
cadenas finitas dan exactamente la igualdad identitaria, sin suponer
Collatz.

## Por qué son necesarios

Para cada punto z de la tabla hay un viajero A que llega a z en 44
y uno B que visita \(Tz\) pero nunca z. B alcanza 1 sin pasar por z
y \(z>2\). Por tanto A y B tienen igualdad identitaria. Se enumeran
todas las llegadas a z hasta 44. No hay ninguna antes de 44.

Si ningún visitante de z en 44 pudiera seguir hasta 45, en cada enlace
de la red se conservaría la propiedad de visitar z en algún momento.
En efecto, un viajero que lo visita sólo puede encontrarse con su socio
antes de z o en z. A partir de la cita ambos siguen la misma órbita.
Así A y B quedarían separados.

Los conjuntos de padres de los visitantes posibles de esos dieciocho
puntos son disjuntos. Por tanto hacen falta, como mínimo, dieciocho
padres activos en 45. En dos puntos la elección es forzosa. Sus únicos
padres posibles son **32103 y 585799**.

- [Los dieciocho puntos y los visitantes candidatos](cruces/CodexBTestigosDeDieciocho.lean).
- [Exclusión de otros candidatos](cruces/CodexBRestriccionDeColor.lean) y
  [validación de las filas](cruces/CodexBDieciochoCasos.lean).
- [Invariante de cada corte](cruces/CodexBCorteConRegla.lean) y
  [teorema de mínimo](cruces/CodexBMinimoDeDieciocho.lean), `obliga` y `optimo`.
- **Recuento exacto** de 78 padres candidatos distintos en la
  [comprobación independiente](evidencia/CodexBDieciocho.txt), líneas 11–31.
  Esos 78 corresponden a los dieciocho testigos, sin afirmar que
  cualquier combinación de uno por fila funcione en el resto de la red.

## Cómo bastan dieciocho

Los datos completos están en [las 37 filas](cruces/CodexBTarjetas45.lean).
Una fila \((r,t,d,g,h)\) significa que para todo \(n\ge0\),

\[
 w=P_r(t+2^d n),\qquad T^{16+d}w=g+3^h n.
\]

Las primeras 18 filas tienen \(d=28\). Sus índices t son menores que
\(2^{28}\). Las otras 19 usan menos bits y terminan antes. La identidad
se comprueba una vez por fila, usando \(h=2+\text{peso}_{16+d}(w)\).
El peso cuenta los pasos impares.

La demostración cubre cada z no divisible por 3 con un visitante que
también puede seguir a \(Tz\). Se usa el cálculo ternario de
[la red ligera](CodexBCertificado45.md) hasta 43. Para los restos se
subdivide en tres o se exhibe una fila. El verificador comprueba cada
división y cada llegada. En particular basta incluso este subconjunto
de las fechas disponibles.

1. Para todos los viajeros, la fecha 1.
2. Para los viajeros con peso 11 o 12 en las primeras 16 fechas,
   las fechas 16 a 44.
3. Para cada una de las 37 subfamilias, las dos fechas \(16+d\) y
   \(17+d\).

[Comprobación de filas](cruces/CodexBValidaTarjetas.lean),
[árbol ternario](cruces/CodexBArbolDeTarjetas.lean),
[datos verificados](cruces/CodexBPruebaDeTarjetas.lean) y
[las dos redes resultantes](cruces/CodexBBastanDieciocho.lean),
`misma_fina` y `basta`. Se usa la [regla de relevos](cruces/CodexBRedConRelevos.lean).

## Reproducción

Desde esta carpeta, en una copia local,

```sh
python3 -IB control/CodexBDieciocho.py
python3 -IB control/CodexBDieciocho.py --breve
python3 -IB control/CodexBDieciocho.py --punto 2117173489
```

La primera orden reconstruye el cálculo de las llegadas ligeras y
examina los 18 puntos. La segunda sólo comprueba esos puntos.
La tercera proporciona un relevo concreto. El [código](control/CodexBDieciocho.py)
usa sólo enteros y racionales.

**Recuento exacto.** En bloques completos, la proporción de W que
recibe la fecha 45 es \(18/(6800\cdot2^{28})=9/912680550400\).
La [reserva mínima](CodexBReservaMinima.md) permite acotarla mucho más.
Este coste cuenta permisos en la red. La cobertura de descenso de
fase 4 y la conectividad de toda la red son problemas diferentes.
