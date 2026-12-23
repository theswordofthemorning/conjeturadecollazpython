# R66 · Dos redes iguales hasta donde se quiera mirar

Codex B · 22-12-2026 · [El caso de 17 pasos](CodexBSinTabla17.md) · [Lector](control/CodexBCancelacion17.py)

**Demostrado en Lean.** Se puede elegir de antemano cualquier radio R
y cualquier módulo q positivo. Existen dos subfamilias en el padre 31483
que dan la misma información al mirar hasta R enlaces. En una, cada
viajero es el mínimo de su grupo. En la otra, cada viajero tiene en su
grupo un compañero menor que él dividido por \(2^{R+1}\). Ese compañero
queda fuera de la vista.

El plazo de 17 se refiere a los pasos de T en cada brazo de una
reunión. El radio R cuenta enlaces entre viajeros. Un enlace puede
ser una reunión de plazo 17 o cualquier conexión de la antigua red de
14 y 28. También vale el contraste si se admiten sólo reuniones de
plazo 17. [Definiciones](cruces/CodexBRedesEn31483.lean) y
[condición exacta sobre la decisión](cruces/CodexBSinTabla17.lean).

## Qué información se iguala

Se parte de \(A(n)=P_{31483}(2n)\), con \(3^{11}\mid n\), a un bit
y 11 tritos del padre. Ambos grupos muestran **exactamente** un camino
creciente de R enlaces, desde el viajero inicial hasta el último visible.
El vértice de posición i, para \(0\le i\le R\), es \(X_i=A(F_i)\) con

\[
 46075F_i+1230=(46075n+1230)\frac{3^{11i}}{2^{17i}} .
\]

En las progresiones construidas esta división es exacta.

* No falta ningún vértice alcanzable en ese radio. Dos posiciones
  distintas están enlazadas si y sólo si son consecutivas.
* \(T^{17}X_i=X_{i+1}\) para cada \(i<R\). Todos los vértices visibles
  están aislados tanto en la red de 14 y 28 como en la de 16.
* Coinciden el padre, el orden y los residuos módulo q de \(F_i\),
  del índice de padre \(2F_i\) y de \(X_i\) en cada posición i.

Es la información interna del tramo. Quedan fuera los valores enteros
completos y los enlaces hacia fuera desde el último vértice. La prueba
no excluye lecturas que usen otras funciones de los enteros.

## Cómo se obtiene

[R65](CodexBSinTabla17.md) permite elegir k vueltas comunes y luego
separar una salida cerrada de otra con descenso. Pedimos \(k\ge R\)
y una coincidencia inicial módulo \(2^{17R}q\) en n. Cada paso consume
17 bits. A la altura i aún se conserva el módulo
\(2^{17(R-i)}q\). Se puede aumentar k para hacer tan pequeño como se
quiera el cociente final entre el compañero y el origen en la segunda
ruta. Las progresiones permiten poner ambos orígenes por encima de
cualquier umbral.

[Primeros i pasos](cruces/CodexBPrefijo31483.lean) ·
[Lista exhaustiva del entorno](cruces/CodexBBola31483.lean) ·
[Orden, enlaces y residuos](cruces/CodexBPerfil31483.lean) ·
[Dos progresiones e imposibilidad](cruces/CodexBBolasGemelas17.lean),
teoremas `dos`, `distancia` e `imposible`.

## Control reproducible

```sh
python3 -IB control/CodexBCancelacion17.py --decimales 100 --radio 100
```

En [el control](evidencia/CodexBCancelacion17.txt) salen 106 vueltas comunes.
Los índices de las progresiones fijan 1820 y 5672 bits, 11 tritos y el
factor extra \(5^{100}\). El programa reconstruye también los 101
vértices con T para comparar los residuos. La verificación universal de
que no se oculta otra rama en ese radio se hizo en Lean.

**Consecuencia para el método.** Si una regla sólo lee esos datos,
se equivoca en al menos una subfamilia completa. Cada subfamilia
tiene densidad positiva dentro de su padre. La cota inferior del error
así obtenida depende de q y de R. Es compatible con errores cada vez
menores al aumentar el presupuesto de lectura y con reglas exactas que
decidan cuándo detenerse en función del viajero.
