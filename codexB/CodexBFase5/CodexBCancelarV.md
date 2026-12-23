# Qué hace perder una V al borrar pasos

[Inicio](README.md) · [Dos sumas](CodexBMedidaV.md) · [Comparación sobre hojas](CodexBIgualdadV.md)

El atajo \(T\) divide los pares por dos y manda el impar \(a\) a
\((3a+1)/2\). Incluimos \(T(1)=2\). Las fechas de esta ficha son de T.

**Pregunta.** Si el registro muestra una reunión, ¿se puede retroceder
el mismo número de pasos en ambos caminos y seguir viendo una reunión?
En cada V se puede perder precisamente el dato que hace falta para volver.

## Una condición local exacta

**Demostrado en Lean.** Sea S una lista finita de orígenes positivos
sin duplicados. Hasta el plazo d admitimos dos pruebas.

* **Reloj.** Distintos orígenes de S tienen distintos destinos al paso d.
  Equivale a no encontrarse a igual fecha en ningún paso hasta d.
* **V.** Para \(x,y\in S\), incluso si \(x=y\), exigimos
  \[
    T^i x=T^{i+j}y,\quad i+j\le d
    \quad\Longrightarrow\quad x=T^j y .
  \]
  Esta regla implica la anterior al tomar \(j=0\).

La segunda regla equivale a cada una de estas condiciones.

1. Basta exigir la implicación cuando \(i+j=d\). Se prolonga un
   encuentro anterior avanzando los dos relojes por igual.
2. T es inyectiva sobre todos los sitios usados a fechas \(0,\ldots,d-1\).
   Para la ida se cancela la parte anterior al encuentro. Para la vuelta
   se retrocede una arista cada vez.
3. Para cada \(v=6k+4\), como máximo uno de los sitios
   \(2k+1\) y \(v\) está entre los usados. Son las dos entradas
   al paso de T que da \(v/2\).

**Cuidado con los mapas.** En el mapa clásico C que hace \(3a+1\) al
impar, las dos entradas de la V de vértice v son el impar y **2v**.
El atajo incorpora la división que sigue al impar. La pareja que se
vigila para T es el impar y **v**. Aquí se trabaja con las colisiones
de T y se etiqueta cada una con la V clásica correspondiente.

Pruebas [ultima, local_iff y uves](lean/CodexBCancelarV.lean).
Por ejemplo, para 9 y 69 se llega a 26 a fechas 5 y 3. Sus entradas
son 17 y 52. En el mapa clásico se ve la V de 52, con 17 y 104.
Hasta d igual a 8 los dos destinos de T siguen siendo distintos.

## Si se exige a todo plazo

**Demostrado en Lean.** Fijemos una clase de reunión, con los dos
relojes libres. Si la clase desemboca en un ciclo, solo se pueden
escoger puntos del ciclo. Todos ellos juntos cumplen. Si la clase
escapa, los escogidos deben pertenecer a un solo camino. Cualquier
subconjunto finito de ese camino cumple.

En efecto, si una trayectoria repite, cancelar el prefijo previo al
ciclo exige que su inicio vuelva a sí mismo. Si dos trayectorias se
reúnen, cancelar el prefijo más corto obliga a que un origen alcance
al otro. Para una selección finita en una clase de fuga se toma el
primero en ese orden. Todos los seleccionados son iterados suyos.
En un ciclo se puede retroceder dentro del propio ciclo. Las clases
distintas nunca interfieren. Véanse [exige, camino, desde, bucle y
une](lean/CodexBCancelarTotal.lean).

Así, un solo viajero que llega al ciclo desde fuera acaba fallando la
prueba de las V. En alguna ocasión el camino ha usado la entrada de
fuera y la del propio ciclo.

## El caso de los impares múltiplos de tres

Llamaremos hoja al impar \(q\equiv3\bmod 6\), en el árbol de
impares. Tiene antecesores pares en T. Una vez que da su primer
paso queda fuera de los múltiplos de tres para siempre. Por eso ningún
viaje entre hojas tiene longitud positiva.

Para hojas, cancelar de un encuentro deja dos hojas. Es necesario
que sean la misma y que la diferencia de fechas sea cero. Por tanto
la regla de las V equivale a la inyectividad del par
\((q,i)\mapsto T^i q\) para \(q\in S,\ 0\le i\le d\).
Cada recorrido tiene \(d+1\) sitios distintos y los recorridos son
disjuntos. Ahora sí cuentan los extremos en fecha d.

Pruebas [unica y separa](lean/CodexBHojaV.lean),
[uves_y_tramos, sitios y simple](lean/CodexBEmpaque.lean).
El [trío 9, 69 y 75](CodexBTresHojas.md) muestra por qué importa
conservar la ruta además del destino.
