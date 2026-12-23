# Una salida por viajero · R127–130

Codex B · 22 de diciembre de 2026 · [Ruta de investigación](CodexBPlanDeAtaque.md)

Raíz → los 6800 padres \(P_r(t)=r+589824t\) → subfamilia por
\(t=c+2^b3^h n\), a \(b\) bits y \(h\) tritos. \(W\) denota todos los
viajeros, con todos sus índices. \(T\) es el atajo que divide por 2
también en el paso impar. Cuenta como fecha ese paso completo.
\(p_i(x)\) cuenta cuántos impares entraron antes de la fecha \(i\).

## R127 · Qué aporta ver dos ramas a la vez

En el [mapa ordenado](CodexBLeerElMapa.md) la primera capa puede
determinar un centro por comparación entre dos vecinos. Cada uno por
separado puede ser insuficiente. El ejemplo más pequeño del recuento
es \(327=P_{327}(0)\).

| Viajero | Fecha propia | Fecha de 327 | Punto | Vector hacia 327 |
|---|---:|---:|---:|---:|
| \(1395439=P_{215791}(2)\) | 42 | 22 | 125 | (20, 5) |
| \(1395871=P_{216223}(2)\) | 44 | 5 | 830 | (39, 17) |

El vecino menor tiene mayor razón \(2^h/3^w\), pues \(3^{12}>2^{19}\).
La [inversión](CodexBInversiones.md) identifica el centro. A radio
cero todavía \(T^{45}(327)=668>4\). El [radio mínimo es 1](cruces/CodexBDosRamasDe327.lean#L70).
**Demostrado en Lean.**

**Recuento exacto** de los primeros viajeros, a índice cero en cada padre.
Radio cero en 18 casos, uno en 551 casos y al menos dos en 6231 casos.
En los 551 hay 486 con una repetición visible y 65 detectados al comparar
dos ramas, sin repetición visible ni inversión estricta entre el centro
y un solo vecino. La última casilla agrupa todos los radios mayores.
Se pueden consultar el [resumen](evidencia/CodexBPrimeraLectura.txt),
[las filas](evidencia/CodexBPrimeraLectura.csv) y los programas
[Python](control/CodexBPrimeraLectura.py) y [C++](control/CodexBPrimeraLectura.cpp). El [contraste independiente](evidencia/CodexBContrastePrimeraLectura.txt)
revisó los 6800 centros y 23 399 681 citas contando las multiplicidades.

## R128 · Elegir una sola visita de cada punto

Sea \(C=W\cup\{z:3\nmid z\}\). En cada \(z\in C\), de todas las visitas
\(T^i(w)=z\) con \(w\in W\), elegimos la de menor fecha, en caso de empate
la de mayor peso, y a igualdad de ambos la de menor origen. El origen
es \(\pi(z)\) y la fecha su edad. Por la cobertura previa, la edad es
menor que 45. Si \(z\) es un positivo fuera de \(C\), seguimos \(T\)
hasta la primera entrada en \(C\) y tomamos allí la proyección.
Todo viajero se proyecta en sí mismo.

Si una visita es la elegida, también lo son todos sus prefijos. Una
mejor visita en un prefijo mejoraría la llegada final al prolongar por
la misma cola. Sea \(k(w)\) la primera fecha cuya visita pierde esta
elección. Escribimos

\[
 z_w=T^{k(w)}w,\qquad F(w)=\pi(z_w),\qquad j(w)=\operatorname{edad}(z_w).
\]

Valen \(6\le k(w)\le45,\ j(w)\le k(w)\) y \(j(w)<k(F(w))\).
Al aplicar \(T\), la proyección se queda donde estaba o da un paso de
\(F\). De aquí, para cualesquiera positivos \(x,y\),

\[
 x\sim y \iff \exists m,n\ge0,\quad F^m(\pi x)=F^n(\pi y).
\]

Si las fechas de un encuentro inicial son \(i,j\), bastan \(m\le i\)
y \(n\le j\). El recíproco usa la reunión real asociada a cada salida.
**Demostrado en Lean** en [elección](cruces/CodexBVisitaElegida.lean#L17),
[entrada](cruces/CodexBEntradaDeTodos.lean), [salida](cruces/CodexBUnaSalida.lean)
y [equivalencia](cruces/CodexBRedFuncional.lean#L54).

## R129 · La tabla finita y su variable libre

Fijados \(w\) y \(D\) con \(k(w)\le D\le45\), al reemplazar \(w\) por
\(w'=w+589824\cdot6^D n\) permanecen \(k,j\). Con
\(p=p_k(w), q=p_j(Fw)\),

\[
 F(w')=F(w)+589824\cdot 2^{D-k+j}3^{D-q+p} n .
\]

Esto vale desde \(n=0\) y da una regla por subfamilia a \(D\) bits y
\(D\) tritos. Basta la profundidad del propio corte. También existe
una tabla uniforme a profundidad 45 en ambos ejes, de tamaño bruto
\(6800\cdot6^{45}\). La fórmula conserva un entero \(n\) libre. Iterar
la tabla puede requerir leer más dígitos de ese entero.

**Demostrado en Lean** en [transporte](cruces/CodexBTrasladoDeLaVisita.lean)
y [tabla](cruces/CodexBTablaDeUnaSalida.lean#L38).

## R130 · Cómo distinguir ciclo y escape

Se marca el último punto propio \(m(w)=T^{k(w)-1}w\). Cada marca
determina su viajero. Todo positivo llega a una marca. Entre \(m(w)\)
y la siguiente marca \(m(Fw)\) transcurren exactamente
\(k(Fw)-j(w)\) fechas, entre 1 y 45, sin otra marca intermedia.
Sumar estos intervalos recupera los tiempos de regreso. Un ciclo de la
red induce un ciclo de la órbita, y una órbita sin repeticiones sigue
sin repeticiones en la red. Para los períodos mínimos se conserva el
orden de las visitas a las marcas.

El viajero \(159\) pasa por 2, 1, 2 en fechas 35, 36 y 37. En la última
cita pierde contra su propia visita de fecha 35. Se tiene \(F(159)=159\)
y es el único ciclo de la red de longitud a lo sumo 81. Un positivo
llega a 1 exactamente cuando su proyección llega a 159.

**Demostrado en Lean** en [159](cruces/CodexBSumidero159.lean#L99),
[primer retorno](cruces/CodexBSeccionDeLaRed.lean#L61),
[reloj](cruces/CodexBRelojDeMarcas.lean#L68) y
[fuga y ciclos](cruces/CodexBFugaEnLaRed.lean#L41).

## Repetir una ruta

```sh
python3 -IB control/CodexBRedFuncional.py 27 --pasos 4 --entradas
python3 -IB control/CodexBRedFuncional.py
```

Por ejemplo \(27\to91\to111\to159\). En los 6800 primeros índices,
4745 salidas son mayores que el viajero, 2054 menores y una igual.
Es un [recuento exacto de esos índices](evidencia/CodexBRedFuncional.txt).
La [cantidad de entradas](CodexBGrados.md) y la
[universalidad de las progresiones](CodexBProgresiones.md) se estudian
para todos los índices.

