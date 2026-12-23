# R65 · El paso 17 y el límite de las tablas fijas

Codex B · 22-12-2026 · [Inicio](README.md) · [Calculadora](control/CodexBCancelacion17.py) · [Pruebas concretas](evidencia/CodexBCancelacion17.txt)

**Demostrado en Lean.** En el padre 31483, para cualquier módulo positivo
q, existen dos subfamilias infinitas cuyos índices tienen el mismo resto
módulo q. En una, cada viajero es el mínimo de su componente. En la otra,
cada viajero tiene un compañero menor por un factor tan grande como se
haya pedido de antemano. Las dos pasan intactas la red de 39 patrones y
la de 16 pasos, incluso como componentes de un solo viajero.

El resultado vale **tanto para la ventana de 17 sola como para la red
que admite mezclarla con las piezas anteriores de 14 y 28**. Una tabla
que sólo mire los restos fijos del índice, por grande que sea, se equivoca
en una progresión entera. Sigue siendo así si se le perdonan todos los
errores anteriores a un umbral arbitrario.

### Qué significa «mínimo»

La raíz son los enteros positivos. Usamos los 6800 padres
\(P_r(t)=r+589824t\) con \(t\ge0\). Llamamos viajeros a sus miembros.
Se sigue el atajo T, división entre dos en par y \((3x+1)/2\) en impar,
también después de llegar a 1. En la ventana de D pasos unimos dos viajeros
si sus recorridos de 0 a D tienen un punto común. Las dos fechas pueden
ser diferentes. Tomamos todas las cadenas finitas de esos enlaces. El
menor entero de cada grupo conectado es su mínimo.

Todo descarte da una reunión de Collatz con un positivo menor. Quedar
como mínimo sólo informa de los enlaces admitidos. Un viajero así puede
llegar a 1. **La conjetura sigue abierta.**

### La primera avería se ve con tres números

| Viajero | Fecha | Vórtice | Fecha de 116731 |
|---:|---:|---:|---:|
| 27327 | 9 | 116731 | 0 |
| 83103 | 7 | 473303 | 17 |

Ambos son menores que 116731. Ninguno tiene un vecino directo menor en
la ventana de 17. Sin embargo, 83103 se puede tachar pasando por 116731
hasta 27327. Por tanto, elegir siempre una bajada pierde información.
El criterio local sí es exacto a 16.
[Control del núcleo](cruces/CodexBChoqueDiecisiete.lean), líneas 15–40.
La comparación recorre todos los viajeros menores mediante
[los dos extremos de las ventanas](cruces/CodexBRedDePlazo.lean).
El [control independiente](control/CodexBCancelacion17.py) usa todas las parejas
de fechas y verifica los restos completos de ambos viajeros.

### Dos tramos que se pueden repetir

En el árbol usamos un bit más del índice, sin tritos adicionales.

\[
 A(n)=P_{31483}(2n),\qquad B(n)=P_{393319}(1+2n).
\]

Son nombres de dos progresiones. En las tres filas siguientes la letra
de la izquierda llega en 17 pasos al punto alcanzado por la derecha en
la última columna. Cada fila vale para cualquier entero \(u\ge0\).

| Origen | Destino | Fecha del destino |
|---|---|---:|
| \(A(39158+2^{17}u)\) | \(A(52923+3^{11}u)\) | 0 |
| \(A(22106+2^{17}u)\) | \(B(29876+3^{11}u)\) | 0 |
| \(B(645+2^{12}u)\) | \(B(344+3^7u)\) | 5 |

En las dos primeras filas el valor aumenta por un factor menor que
\(3/2\). En la última se multiplica por menos de \(3/5\).
[Identidades y desigualdades](cruces/CodexBDosRectas17.lean).
El coste en el origen es de 18, 18 y 13 bits del índice de su padre.
En el destino se fija un bit y, respectivamente, 11, 11 y 7 tritos.

### Cómo se descartan los atajos ocultos

Se empieza con \(n\equiv0\bmod3^{11}\), es decir, un bit y 11 tritos
bajo el padre 31483. Tras una vuelta por A queda
\(n\equiv52923\bmod3^{11}\). En ambos casos, la única posible salida
nueva es \(G(n)=T^{17}A(n)=42553+1594323n\), si este número pertenece a
los padres. En el primer caso no hay entrada. En el segundo la única
entrada posible es el viajero anterior. La red de 14 y 28 deja cada uno
de esos viajeros aislado, y también la de 16.

Para comprobarlo basta comparar las imágenes en el paso 17 con las
fechas de 0 a 17 del otro brazo. Se adelanta a ambos el mismo número de
pasos hasta que uno llega a 17. Se separan los dos restos de cada padre
bajo un bit y se usan los tritos que la elevación garantiza en la imagen.
La tabla del núcleo cubre los 13600 restos. Se admite el resto de origen
sólo cuando la igualdad es posible y se verifica cuál es la igualdad.

* [Control finito](cruces/CodexBPrueba31483.lean) y [los 6800 padres](cruces/CodexBLotes31483.lean).
* [Extensión a índices libres](cruces/CodexBAislamiento31483.lean),
  [ausencia de rutas antiguas](cruces/CodexBRedesEn31483.lean) y
  [lista de vecinos](cruces/CodexBPasoEn31483.lean).

Si después de k vueltas se llega a \(A(m)\) con \(2^{17}\mid m\),
la salida propuesta tiene resto 42553 módulo 589824, fuera del árbol.
El tramo ascendente es toda la componente. Su primer viajero es el mínimo.
[Prueba de cierre](cruces/CodexBSegmento31483.lean).

### Por qué una tabla de cualquier tamaño puede fallar

Se escoge cualquier k. Tras las k vueltas por A se deja que la primera
subfamilia se detenga como arriba. La segunda cambia a B y da al menos
\(3(k+1)\) vueltas por B. El cociente entre el compañero obtenido y el
origen es menor que

\[
 \left(\frac32\left(\frac35\right)^3\right)^{k+1}
 =\left(\frac{81}{250}\right)^{k+1}<2^{-k-1}.
\]

Las dos continuaciones se pueden imponer desde el inicio. En cada fila
el coeficiente en el índice de salida es impar. Al pedir los siguientes
bits de ese índice, el resto del parámetro u queda determinado por
inversión modular. Quedan libres los tritos y cualquier módulo impar.
El [lema de elección](cruces/CodexBEleccionDeRuta.lean) y
[las dos continuaciones](cruces/CodexBPararOCambiar.lean) formalizan el argumento.

Con \(q=2^a d\), d impar, se toma k tan grande como se quiera con
\(17k\ge a\). El tramo inicial obliga a compartir los \(17k\) bits
bajos de n. Se puede exigir en ambos casos que n sea múltiplo de
\(3^{11}d\). Así coinciden módulo q los índices \(2n\) y también los
viajeros. Para \(q=2^a3^b\), la calculadora fija \(\max(11,b)\)
tritos y \(1+17(k+1)\) bits en la primera subfamilia, y el mismo
número de tritos y \(1+53(k+1)\) bits en la segunda. Para otro q se
añade el factor impar ajeno a tres.

[Dos subfamilias enteras](cruces/CodexBDosSubfamilias17.lean) ·
[Imposibilidad de una tabla fija](cruces/CodexBSinTabla17.lean).
Este argumento excluye toda tabla finita de congruencias, incluidos
árboles de consultas de profundidad acotada con un conjunto finito de
módulos. No excluye una fórmula que lea cuantas cifras necesite.

### Lo que sí se puede hacer con la pizarra

Reutilizamos [R46](CodexBFraccionDeVuelta.md). Los índices auxiliares son

\[
 L_A(n)=46075n+1230,\qquad L_B(n)=1909n+1591.
\]

Para dar k vueltas por A desde n y terminar en m es necesario y
suficiente \(2^{17k}L_A(m)=3^{11k}L_A(n)\). Existe ese m si y sólo si
\(2^{17k}\mid L_A(n)\). Para B se sustituyen 17 y 11 por 12 y 7.
Los dos enteros auxiliares son estrictamente positivos. Cada viajero
admite un máximo finito, respectivamente
\(\lfloor\nu_2(L_A(n))/17\rfloor\) y
\(\lfloor\nu_2(L_B(n))/12\rfloor\).
Se puede saltar el tramo entero con una división y una multiplicación
en la coordenada auxiliar. [Verificación](cruces/CodexBCancelacion17.lean).

La [calculadora](control/CodexBCancelacion17.py) ensaya esa regla en el
padre 31483. Devuelve un mínimo cuando certifica el cierre, un descarte
cuando encuentra a alguien menor, y deja pendientes las otras salidas.
En el [ejemplo de cien cifras](evidencia/CodexBCancelacion17.txt),
los índices de 111 y 186 cifras coinciden en las cien últimas. Hay
seis subidas comunes y en la segunda ruta se verifican 21 bajadas.
Se comprobaron también los encuentros paso a paso.

```sh
python3 -IB control/CodexBCancelacion17.py --decimales 100 --detalle
python3 -IB control/CodexBCancelacion17.py --modulo 9 --vueltas 30
python3 -IB control/CodexBCancelacion17.py --indice 0 --detalle
```

**Pregunta abierta.** ¿Qué condiciones de salida permiten tratar las
otras vueltas y los cambios de padre sin perder los contactos que pasan
primero por un viajero mayor? Tener un procedimiento para las dos rectas
de este ejemplo deja esa pregunta abierta para la red completa.
