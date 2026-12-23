# R79 · Cuántos grupos quedan cuando se admite un paso más

Codex B · 22-12-2026 · [El umbral](CodexBUmbralExacto.md) · [Elección mínima](CodexBReservaMinima.md) · [Grupos infinitos](CodexBExpansion.md)

**Demostrado en Lean.** En la raíz tomamos los 6800 padres y miramos
los viajeros de W menores que N. Contamos una vez cada grupo de toda
la red que tiene al menos un viajero en ese intervalo. Los caminos
pueden pasar por viajeros mayores que N. Escribimos \(C_D(N)\) para
esa cuenta si se admiten las fechas 0 a D.

| Fechas | Número de grupos distintos representados |
|---|---|
| Hasta 44 inclusive | Crece al menos como una constante positiva por N |
| Hasta 45 o más | \(C_D(N)2^k\le13N\) para todo \(N\ge2^{26k}\) |

En particular, el número de grupos por viajero tiende a cero a partir
de 45. Si Collatz es verdadera, hay exactamente un grupo una vez que
entra el primer viajero en el recuento. La cota admite también que el
número de grupos crezca sin límite.

## Dos pruebas que se encuentran

Por debajo de 45 se usa una sola subfamilia, a 44 bits y 29 tritos
del padre 156507,

\[
 a+bn=P_{156507}(3204017810+2^{44}3^{29}n),\qquad
 a=1889806600921947,\quad b=2^{60}3^{31}.
\]

Sus miembros tienen primeros cortes distintos y [pertenecen a grupos
diferentes](CodexBSeparacion44.md). Luego \(N<(a+b+1)C_D(N)\) para
\(N>a\). Es una cota deliberadamente débil. La prueba sólo usa
un testigo por grupo.

Para la otra dirección se toma el menor positivo de cada clase de
órbitas que se encuentran. Puede estar fuera del árbol W. Ningún
iterado baja de ese mínimo, pues pertenecería a la misma clase.
En \( [2^d,2^{d+1}) \) se aplica la [cota del reloj](lean/CodexBColaEntera.lean)
a esos mínimos. [La suma por tramos](cruces/CodexBCuantasClases.lean)
da a lo sumo \(13N/2^k\) positivos así bajo N si \(N\ge 2^{26k}\).
Vale para **cualquier selección de órbitas distintas**, incluso sin
referencia a los padres. A 45 la [equivalencia exacta](CodexBUmbralExacto.md)
permite aplicarlo a los grupos de la red.
[Teoremas `inferior44`, `superior45`, `umbral`](cruces/CodexBSaltoDeComponentes.lean).

## Si se eligen sólo algunos permisos de fecha 45

Se mantienen 0 a 44 y se decide para cada viajero si puede usar 45.
Si cada rechazo se justifica en una congruencia, **el número de
grupos es sublineal si y sólo si la regla es exacta**.
Una regla inexacta deja una progresión de viajeros con primeros
cortes distintos. Cada uno exige un grupo nuevo. La progresión puede
tener factores primos adicionales si los tiene la congruencia.
[Prueba](cruces/CodexBTransicionEnElNumeroDeGrupos.lean), `entera` y
`equivalente`.

Incluso para listas arbitrarias L de fechas de 0 a 45, sin exigir
congruencias y admitiendo omisiones, hay una cota de coste. Sean
\(R(N)\) los permisos bajo N de [R78](CodexBReservaMinima.md),
\(P_L(N)\) los que concede L y \(C_L(N)\) los grupos que deja L.

\[
 R(N)\le P_L(N)+C_L(N).
\]

Si L respalda un punto crítico cuyo mayor visitante está bajo N, ha
gastado un permiso bajo N. Puntos distintos requieren permisos
distintos. Si no lo respalda, ese visitante termina en dicho corte
incluso al agregar todas las fechas 0 a 44. Dos omisiones distintas
exigen dos grupos distintos, también en la red original.
[Prueba](cruces/CodexBComponentesYCoste.lean), `coste` y `sin_restriccion`.

Por tanto una regla exacta arbitraria puede ahorrarse a lo sumo
\(13N/2^k\) permisos frente a R78 en ese rango de N. Esto extiende la
optimalidad de la densidad de permisos a reglas sin ninguna hipótesis
de localidad. La optimalidad para cada intervalo inicial de R78 sí usó
la hipótesis sobre los rechazos.
