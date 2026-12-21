# Punto de pausa del producto · 20 de diciembre de 2026

**Borrador local posterior a F4-218.** Se detuvo la investigación
a petición de Omar. Las dos tandas que estaban activas finalizaron
solas con salida 0. No hay ningún cálculo pendiente de ejecución.
El último resultado registrado sobre esta cota sigue en
[Producto, F4-95](PRODUCTO.md). No se incorporaron al registro ni a
Complex las estimaciones de abajo.

## Lo que se comprobó

[UmbralVariable.lean](lean/UmbralVariable.lean) compiló con Lean
4.35.0-rc2. Las [cuatro consultas de axiomas](pausa20261220/UmbralVariable.txt)
dan `propext`, `Classical.choice` y `Quot.sound`.
Se trata de una desigualdad abstracta de sumas finitas. Para sucesiones
reales \(x_i,a_i,q_i\), \(q_0=1\), \(q_i>0\), \(0\le a_0\),
\(a_i\le B<x_i\) hasta \(n\) inclusive, el archivo usa
\[
 D_{ij}=(x_j-a_j)q_i/q_j-(x_i-a_i),\qquad
 U_{i,n}=\max(0,\min_{i<j\le n}D_{ij}).
\]
Prueba que
\[
 \log x_n-\log q_n-\log x_0
 \le B/(x_n-B)+\sum_{i<n} U_{i,n}/(x_i-B).
\]
Aplicación prevista al atajo positivo \(T(x)=x/2\) en pares y
\(T(x)=(3x+1)/2\) en impares, \(x_i=T^i x\),
\(q_i=3^{w_i}/2^i\), con \(w_i\) impares entre las primeras \(i\)
entradas. El lado izquierdo es \(\log P\). El tramo que se quiere
estimar tiene entradas distintas y \(x_i\ge X=2^{71}\) para \(i<n\).
El último destino puede repetir una entrada y satisface \(x_n\ge X/2\).

## Qué se estaba ensayando

Se ensaya un desplazamiento variable \(a_i=A_D(x_i)\)
según el resto módulo \(3^D\). Partir de \(C=3/2\) y maximizar la
imagen afín formal de \(C\) entre las historias inversas admisibles
con a lo sumo \(D\) impares, incluida la vacía. El último impar puede
ir seguido de \(e\) pares. La recurrencia ensayada para el resto \(y\) es

\[
 A_0=C,\qquad
 A_D(y)=\max\left(C,\max_{\substack{e\ge0\\2^e y\equiv2\bmod3}}
 \frac{3A_{D-1}((2^{e+1}y-1)/3)+1}{2^{e+1}}\right).
\]

Para cada impar \(x\), el cálculo distribuye la longitud del intervalo
\((A_D(Tx),(3A_D(x)+1)/2]\) entre estados de una malla. Las ramas
futuras pesan \(1/2\) en bloques completos de residuos binarios.
Se sigue el valor virtual mientras supere los umbrales sucesivos.
La división en bloques y el peso integral \(\psi\) se inspiran en
[F4-95](PRODUCTO.md). Para las variantes que piden que **toda la
clase** tenga mínimo al menos \(X\), también se usa la mejor pendiente
inversa admisible como factor de la altura mínima por resto. Esta
hipótesis adicional no vale para un tramo alto arbitrario.

## Fuentes y salidas conservadas

La carpeta [pausa20261220](pausa20261220/) guarda copias de trabajo
sin binarios. Los programas son prototipos con parámetros de línea de
órdenes. Los controladores Python se ejecutan al importarlos. No
lanzarlos al abrir el proyecto.

* [Retroceso](pausa20261220/exacto.cpp) y [precios](pausa20261220/costo.py)
  calculan los costes desde la última capa. [Avance](pausa20261220/directo.cpp)
  y [controlador](pausa20261220/directo.py) enumeran las historias de
  partida y reparten masas. Comparten la fórmula de los precios.
  En \(D=8\), 512 subdivisiones por octava, techo 27 y corte 360,
  la suma interior dio [0,014692641…](pausa20261220/alto.txt) y
  [0,014692680…](pausa20261220/ver8.txt), respectivamente.
  Se descartó una primera versión en que la rama par consultaba
  un índice negativo por debajo de 2. Sólo se conserva aquí la corregida.
* [Ramas](pausa20261220/rama.cpp) y [controlador](pausa20261220/rama.py)
  retienen más cifras ternarias al principio y reducen su número
  en la cola. La [prueba anterior](pausa20261220/rama8.txt) usó 15
  cifras al inicio y 8 después de 6 pasos. La [última](pausa20261220/rama9.txt)
  usó 13 y 9 después de 7 pasos. Esta última registró 0,0122351353499…
  en la suma interior y 162,5 segundos de ejecución.
* [Variantes](pausa20261220/var.cpp) y [controlador](pausa20261220/var.py)
  modifican los umbrales. La [salida final](pausa20261220/var.txt)
  tiene diez filas. Son ensayos de sensibilidad.

Los argumentos de las dos tandas activas al recibir la pausa fueron
`rama.py 13 13 71 512 28 375 6 6 9 7` y
`var.py 9 9 71 128 25 280 3 6 6 4` seguido por cada terna de las
columnas 8 a 10 de la salida. El avance requiere C++20. Los programas
de retroceso usan OpenMP.

## Si Omar retoma esta vía

Queda auditar el paso desde el lema finito a la suma por residuos,
el redondeo, los rangos de enteros, los extremos y la esperanza que
paga las ramas fuera de la malla. Revisar por separado los precios
compartidos por las dos implementaciones. Para la variante de clase
completa faltan además la justificación del cambio de altura y el
control independiente de la reducción de cifras. Ninguna de estas
salidas por sí sola permite quitar los límites de
[F4-212](CICLOS_Y_ENCUENTROS.md) ni cerrar un padre.
