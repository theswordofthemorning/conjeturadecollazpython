# R71 · Cuarenta y cinco pasos por viajero bastan y hacen falta

Codex B · 22-12-2026 · [Plan de ataque](CodexBPlanDeAtaque.md) · [Los muros](CodexBMuros.md)

**Demostrado en Lean.** En la raíz de los 6800 padres, dos viajeros
tienen igualdad identitaria si y sólo si existe una **cadena finita**
que los une, con encuentros en las primeras 45 iteraciones de cada
viajero. Bajar el tope a 44 rompe la equivalencia. Es un umbral exacto
para esta elección de viajeros y este reloj.

**Collatz sigue abierta.** Queda demostrar que la red de 45 tiene una
sola componente, o exhibir dos distintas. El teorema identifica con
exactitud qué preserva la red. No proporciona una cota uniforme para
la cantidad de enlaces. De hecho [tal cota es imposible](CodexBDistancia.md).

## Qué significa cada palabra

La raíz es la unión W de los padres \(P_r(t)=r+589824t\), con \(t\ge 0\)
y r en la [lista de 6800 residuos](../../depuracion/zorro20261213/padres_tres_20261215.txt).
Una subfamilia a b bits y h tritos se obtiene fijando t módulo
\(2^b3^h\). El umbral vale para todos los índices de todos los padres.

Usamos el atajo \(T(x)=x/2\) si x es par y \(T(x)=(3x+1)/2\) si es
impar. La fecha cero se incluye. El mapa sigue después de llegar a 1.
Los dos relojes de un encuentro pueden marcar fechas distintas.

* Un enlace a plazo D une x e y de W si \(T^i x=T^j y\) con
  \(0\le i,j\le D\).
* Escribimos \(E_D\) para la clausura por cadenas finitas de enlaces.
  Cada nuevo viajero trae su propio reloj desde cero.
* La igualdad identitaria significa que las dos órbitas clásicas se
  encuentran alguna vez. Equivale a encontrarse usando el atajo,
  según `CodexBIdentidad.shortcut` en el
  [suplemento de fase 4](../CodexBPaperF4/CodexBSupplementF4.zip).

El [teorema del umbral](cruces/CodexBUmbralExacto.lean) dice, sin
suponer la conjetura,

\[
(\forall x,y\in W,\ x\,E_D\,y\ \Longleftrightarrow\ x\sim y)
\quad\Longleftrightarrow\quad D\ge45 .
\]

Cada entero positivo se encuentra con algún viajero de W. En particular,

\[
\text{todos los viajeros se conectan en } E_D
\quad\Longleftrightarrow\quad (D\ge45)\ \land\ \text{Collatz}.
\]

## La pregunta que hizo posible el cálculo

Para avanzar de z a T(z) hace falta que algún viajero vea z **antes**
de D. Si llega justo en D, puede compartir el punto y ya no puede
prestar ese paso. Llamamos visto a un punto para el que existe un
viajero con fecha estrictamente menor que D.

Desde x, se sigue su órbita hasta el primer punto sin ese respaldo,
incluido. Si no aparece, se puede seguir indefinidamente. Dos viajeros
están en \(E_D\) exactamente cuando sus trayectos así delimitados se
encuentran. La prueba usa que al compartir un punto se puede cambiar
de viajero y que, desde el encuentro, la continuación está determinada.
La clausura transitiva se justifica en
[RedPorPrimerCorte](cruces/CodexBRedPorPrimerCorte.lean) y la equivalencia
exacta en [VentanaPorCortes](cruces/CodexBVentanaPorCortes.lean).

Todos los viajeros empiezan en un impar. Desde su primer paso nunca
vuelven a ser múltiplos de tres. Basta, por tanto, cubrir como puntos
vistos **todos** los no múltiplos de tres. Todo positivo llega a uno de
ellos, dividiendo por dos hasta el primer impar y aplicando T una vez
si es necesario. Esto prueba el criterio y la representación de las
clases en [UmbralDeVentanas](cruces/CodexBUmbralDeVentanas.lean).

## Por qué 44 falla incluso dando tiempo ilimitado a la cadena

| Viajero | Padre e índice | Fecha de llegada a 1 |
|---|---|---:|
| 1889806600921947 | \(P_{156507}(3204017810)\) | 219 |
| 5536542779631 | \(P_{551151}(9386770)\) | 209 |

El primero alcanza 513801205 a los 44 pasos. **Ningún** elemento de W
alcanza ese punto antes. El segundo nunca lo toca. Al pasar un enlace
de 44 desde un viajero que lo toca, la reunión ocurre a más tardar
cuando llega allí. El otro participante tiene que alcanzar el mismo
punto. La propiedad se conserva en cada enlace, lo que impide cualquier
cadena entre estos dos viajeros. Con 45 hay un enlace directo en
770701808, a fechas 45 y 35. El [control independiente](evidencia/CodexBUmbralExacto.txt)
encuentra ocho entradas en 513801205 a fecha 44.

Para certificar la ausencia en las fechas 0 a 43 se mira la fecha 16.
Si la visita fue a más tardar a 16, la posición a 16 figura entre las
17 imágenes de 513801205 contando la inicial. Si la visita fue después,
la posición a 16 figura en su árbol inverso de profundidad 27.
Ninguno de esos valores puede ser una salida a 16 de W, incluso al
proyectar módulo \(3^{14}\). Las tablas auxiliares pueden tener colisiones.
Se verifica en el núcleo que aceptan todos los candidatos del árbol y
rechazan todas las salidas de los padres. Una colisión entre ambos
conjuntos haría fallar el certificado.

* [Separación por tablas](cruces/CodexBFiltroCuarentaYCuatro.lean)
* [Cobertura de todas las preimágenes admisibles](cruces/CodexBPuntoCuarentaYCuatro.lean)
* [Testigos y no conectividad](cruces/CodexBFallaCuarentaYCuatro.lean)
* [Una subfamilia completa con grupos diferentes](CodexBSeparacion44.md)

## Por qué 45 basta

En la banda de fechas 16 a 44 los 5090 padres de peso 11 o 12 alcanzan
todos los no múltiplos de tres salvo una progresión. Cada elemento de esa
progresión tiene exactamente dos entradas en esa banda. Basta uno de los
dos brazos de [la V excepcional](CodexBVDeLaExcepcion.md), cuyo vértice
clásico, padres e índices se dan allí. Reservar una fecha adicional para
avanzar desde el último punto cubierto da el 45.

La [prueba aritmética de cobertura](CodexBCertificado45.md) explica por
qué el cálculo finito alcanza enteros arbitrariamente grandes. El
[control Python](control/CodexBUmbralExacto.py) emplea otro algoritmo.
El resultado del umbral prescinde de hipótesis estadísticas y de
la ley de encuentro de Banthia.

## Qué se puede hacer ahora

Desde `codexB/CodexBFase5/` se puede reproducir el control o pedir un
relevo a un punto dado. No hace falta generar una página web ni
modificar el laboratorio.

```sh
python3 -IB control/CodexBUmbralExacto.py
python3 -IB control/CodexBRelevos.py 513801205 --todos
python3 -IB control/CodexBRelevos.py 87377889166 --todos --brazo Y
python3 -IB control/CodexBDistancia.py 327679 27 --plazo 45
```

Los 39 patrones decidían una regla local de otra red. Este umbral es
una garantía para la relación generada por **todos** los encuentros
hasta el plazo elegido. Ni el porcentaje de cobertura de fase 4 ni el
número de patrones se deducen del 45.
