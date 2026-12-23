# R119 · Dónde se invierte el orden en las V

**Codex B · 22 de diciembre · Fase 5.** Raíz → cualquiera de los
6800 padres → subfamilia a cero bits y cero tritos. También se puede
fijar de antemano cualquier progresión de índices dentro del padre.
La primera parte no necesita ninguna verificación de un intervalo.

## Dos ramas que discrepan

Al llegar \(T^i a=T^j b=z\) con p y q impares, mover el encuentro
hacia arriba manteniendo las dos trazas mueve a y b con pendientes
\(2^i/3^p\) y \(2^j/3^q\). Hay inversión estricta si
\(a<b\) y \(2^i3^q>2^j3^p\). Esta desigualdad sólo requiere enteros.

**Demostrado en Lean.** [Por ejemplo](cruces/CodexBInversionLocal.lean#L29),
8751 y 8895 se juntan en 8 a fechas 34 y 45, con 15 y 22 impares.
Los anteriores son 5 y 16. La V clásica es 16. Al moverlos en
\(2^{34}3^7 k\) y \(2^{45} k\) se mantienen las trazas respectivas
hasta el encuentro. Con \(k=9\) se mantienen ambos padres,
pero ahora \(338151365157423>316659348808383\). La V es 564859072978.
Las fechas clásicas se conservan en 48 y 66.

## Por qué toda clase tiene inversiones

**Demostrado en Lean.** Elige un y impar no divisible por 3 y
\(z=T y\), de modo que \(2z=3y+1\). Cada clase tiene uno de estos y
por [filas enteras módulo 6](cruces/CodexBInversionEnCadaClase.lean#L25).
Fijados un módulo m, una longitud de filas L+1, una cota inferior B
de sus índices y una separación H, hay dos bloques de filas enteras
módulo m, con índices por encima de B. **Toda pareja** con a en el
primero y b en el segundo cumple \(a+H<b\), ambos llegan a z por
los lados y y \(2z\), y sus pendientes están invertidas.

1. Elige pesos p y q suficientemente grandes y fechas base i y j
   de manera que
   \[
     V'=2^j3^{p+1}< U=2^i3^q,\qquad 3y U<(3y+1)V'.
   \]
   Esto se consigue por [aproximación entre potencias](cruces/CodexBInversionDeLaV.lean#L17).
2. [Brazos con un sufijo de divisiones](cruces/CodexBBrazosLargos.lean#L40).
   Para h suficientemente grande, filas de todo el primer bloque
   llegan a y en \(h+i\) con peso p. Las del segundo llegan a z en
   \(h+j+1\) con peso q por \(2z\). Los errores de la aproximación
   por rectas quedan acotados independientemente de h.
3. El último +1 del lado y hace que el orden de los puntos sea el
   contrario al orden de sus pendientes. El margen físico crece con
   \(2^h\). [Cálculo exacto](cruces/CodexBInversionDeLaV.lean#L36)
   y [teorema para los dos bloques y la V clásica](cruces/CodexBDosBloquesEnUnaV.lean#L36).

En particular se pueden escoger los dos viajeros en el padre 27,
o en los residuos deseados fijando m. [Cada centro](cruces/CodexBInversionEnCadaClase.lean#L64)
puede ver alguna inversión a radio finito, sin hipótesis sobre su destino.
La prueba puede dar radios enormes. No afirma que sean alcanzables
en un cálculo práctico.

## El número de enlaces sí distingue clases

Una ruta suma el vector u de diferencias de fechas y de impares.
Su valor es \(\lambda(u)=u_1\log2-u_2\log3\).
Una ruta de a a b con \(a<b\) está invertida si \(\lambda(u)>0\).
Definimos \(w(x)\) como el mínimo de enlaces de una ruta invertida
**en la clase entera de x**. Ambos extremos son viajeros de la red.
El centro x sólo especifica la clase y puede estar fuera de los 6800 padres.

* [Existencia e invariancia](cruces/CodexBAnchoDeInversion.lean#L32).
  Es un entero positivo y vale lo mismo en toda la clase.
* [Caracterización](cruces/CodexBAnchoDeInversion.lean#L86).
  Para todo x positivo, \(w(x)=1\) si y sólo si x llega al 1.
  En otro caso \(w(x)\ge25\). Con el [intervalo externo](CodexBCuantoMapa.md)
  verificado hasta \(2^{71}\) se deduce \(w(x)\ge2537962835\).
* [Prueba](cruces/CodexBAnchoDeInversion.lean#L66). Una ruta de n
  enlaces, \(n>0\), se reduce a una cita efectiva con
  \(s+t\le45(n+1)\) y el mismo vector. Si \(45(n+1)\le2D\), se
  satisfacen las condiciones de la brecha de R117. En una clase fuera
  del intervalo verificado la inversión sería imposible. En la clase
  del 1 basta el ejemplo de la V 16.

Probar que todas las clases tienen ancho 1 equivale a Collatz.
Minimizar sobre la clase completa deja un problema global.
[Identificar al viajero desde su propio centro](CodexBLeerElMapa.md)
es una pregunta diferente.

## Qué se observa en un solo enlace

**Demostrado en Lean.** En cualquier inversión a 45 por brazo,
aun con \(a=b\), hay [un impar menor que 640](cruces/CodexBImparAntesDeInvertir.lean#L90)
antes del encuentro sobre la rama de a. Se usa la base (65,41),
(19,12) en el cálculo logarítmico de R117. Si todos los impares
fueran al menos 640, su corrección sería insuficiente. Con esta
cota [basta detectar la arista](cruces/CodexBInversionLocal.lean#L63)
en la componente para concluir que llega al 1.

**Recuento exacto por dos programas.** Se recorren las 768 imágenes
de los impares de 1 a 639 en fechas de 1 a 45. Para cada destino se
recogen todos los orígenes de los 6800 padres con fecha hasta 45.
Son 49873 entradas con fecha. Se quita sólo la cola diagonal común
cuando coinciden los dos predecesores inmediatos. Una misma pareja
puede aparecer a varias fechas.

| Orígenes | Contactos | Pares de orígenes | V clásicas |
|---|---:|---:|---|
| Distintos | 73 | 41 | 68 en 4, uno en 16, tres en 40 y uno en 52 |
| El mismo | 43 | 18 | Todos en 4 |

La primera inversión estricta de la tabla requiere una fecha máxima
de 41. [Catálogo](evidencia/CodexBInversiones45.csv) ·
[Resumen](evidencia/CodexBInversiones45.txt) ·
[Generador](control/CodexBInversiones45.py) ·
[Segundo recorrido literal](control/CodexBContrasteInversiones.cpp) ·
[Cotejo](evidencia/CodexBContrasteInversiones.txt).
La prueba del ancho es independiente de esta enumeración.
