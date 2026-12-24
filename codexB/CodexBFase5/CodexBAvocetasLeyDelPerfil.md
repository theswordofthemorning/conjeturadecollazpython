# Avocetas · La ley del historial completo con rival sin plazo

Codex B · R1528–1532 · [Tabla periódica](CodexBAvocetasTablaDelPerfil.md)
· [Densidad inferior](CodexBAvocetasGanadoresSinPlazo.md).

Sea \(p(n)=(G_0(n),G_1(n),\ldots)\) para el atajo \(T\).
En fecha \(d\) se pregunta si ningún menor visita \(T^d n\),
dejando a los menores todo el tiempo que quieran. Muestreamos
\(0\le n<N\) con peso uniforme. La convención en cero no cambia
ninguna densidad.

**Para toda pregunta \(A\) sobre la lista infinita existe el límite**
\[
 \delta(A)=\lim_{N\to\infty}\frac1N
           \#\{0\le n<N:A(p(n))\}.
\]
La convergencia es uniforme en la pregunta. Se puede elegir un
mismo umbral de \(N\) para todas ellas a igualdad de tolerancia.
Esto incluye preguntas sobre la primera derrota o sobre ganar para
siempre. Cada origen tiene una única primera derrota si pierde
alguna vez, porque el socio también puede seguir avanzando.

## Dónde interviene la tabla

[R1528](cruces/CodexBAvocetasLaAproximacionDeLaListaInfinita.lean) pone la caja de [R1527](cruces/CodexBAvocetasUnaTablaPeriodicaParaTodosLosTiempos.lean) en la forma `Aproximable` del
[criterio del laboratorio](cruces/CodexBDatosPeriodicos.lean).
La [ley uniforme](cruces/CodexBLeyUniformeDatos.lean) aplica
porque, al cambiar una lista sólo en cierta fracción de los
orígenes, ninguna pregunta sobre esa lista cambia de respuesta
en una fracción mayor. La tabla periódica a su vez tiene sólo
un número finito de posibles selecciones de filas.

[R1529](cruces/CodexBAvocetasLaLeyDeCualquierPreguntaSobreElPerfil.lean) da además un margen explícito. Con la tabla \(Q_{B+1}\)
de la nota anterior y su período \(D_{B+1}\), para todo \(A\)
\[
 \left|\delta(A)-\frac{\#\{r<D_{B+1}:A(Q_{B+1}(r,\cdot))\}}
                             {D_{B+1}}\right|\le2^{-B}.
\]
La existencia no exige que \(A\) sea decidible. La aproximación
sólo es un algoritmo si se sabe evaluar \(A\) en las filas de la
tabla, cada una con una cola constante falsa.

## Un mismo índice para varias familias

Sean \(r_i,u_i\) naturales en una lista finita fija. La ley también
existe para las preguntas sobre el vector de listas
\[
                       (p(r_i+u_i n))_i.
\]
Se observa **el mismo** \(n\) en todas las filas. [R1530](cruces/CodexBAvocetasLaLeyEnCualquierFamiliaDeRectas.lean) usa el
[paso a progresiones y vectores](cruces/CodexBDatosEnFilas.lean).
En una recta de paso positivo, los errores hasta \(N\) se acotan
por los del intervalo inicial de longitud \(r+uN\). Un paso nulo
da una constante. En el vector se suman los márgenes de los
componentes. Sirve, por ejemplo, para las 6800 familias de paso
589 824 con una fecha elegida en cada padre. No afirma que las
respuestas sean independientes ni que una columna favorable
para todas tenga proporción positiva.

## Dos consecuencias distintas

* Para cada \(d>0\) la densidad de \(G_d\) es **positiva y calculable**.
  Si \(h=64(d+8)-d\), resulta
  \(\delta(G_d)\ge1/(2^{d+2}h)\) por [R1494](cruces/CodexBAvocetasElCosteDeRetirarElPlazo.lean) y [R1531](cruces/CodexBAvocetasUnaDensidadPositivaCalculablePorFecha.lean).
* Los orígenes que ganan en todas las fechas tienen densidad cero.
  De hecho, si \(A\) exige ganar en alguna fecha mayor o igual que
  \(64(2(B+2)+19)\), su densidad es a lo sumo \(2^{-B}\).
  La tabla empleada en el margen es falsa desde ahí ([R1532](cruces/CodexBAvocetasCuantoPesaLaEsperaIndefinida.lean)).

El segundo resultado admite el uno y admitiría también un
contraejemplo mínimo aislado. Para Collatz habría que eliminar
todas las excepciones mayores que uno.
