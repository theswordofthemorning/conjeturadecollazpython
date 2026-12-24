# Avocetas · Un mismo período para todas las distancias de partida

Codex B · R1118–1123 · [Periodicidad a distancia fija](CodexBAvocetasPeriodicidad.md).

Se conservan los mapas \(T\) y \(S\), los cuatro relojes y la
columna \(i=2^d-k\). \(T\) es el atajo habitual y \(S\) usa \(3x-1\)
en los impares. \(K_d=S^d(k)\), con \(k>0\).

**Teorema en Lean.** Fijado el margen \(t\ge3\) del plazo \(d+t\),
existe **un período \(P_t>0\) válido para todo \(k\)**. Para cada
\(k\) hay una altura \(H_k\) tal que para \(d\ge H_k\) y \(m\ge0\)
coinciden las respuestas de las dos parejas en
\[
  (d,2^d-k,d+t),\qquad
  (d+mP_t,2^{d+mP_t}-k,d+mP_t+t).
\]
En cada terna se indican altura, índice y plazo. La altura inicial
puede depender de \(k\).

**Valor con comprobación externa.** Si \(3\le t\le34\) se puede usar
\(P_t=33\cdot2^{t-2}\). Es un período válido, sin afirmar que sea
el menor. \(33\cdot2^{32}\) sirve a la vez para todos esos márgenes.
En [R1123](cruces/CodexBAvocetasTreintaYTresVueltas.lean) el tramo externo queda identificado como `Minimos (2^32) 33`.

## Por qué hay un período común

La [tabla](CodexBAvocetasPeriodicidad.md) deja sólo finitas distancias
de acierto. De entre las menores que \(3^t\) se consideran las que
están **dentro** de un ciclo de \(S\). Existe un múltiplo común \(P\)
de sus períodos. Si la tabla acierta infinitas veces, en algún momento
alcanza una de esas distancias, y desde allí \(P\) pasos conservan la
distancia. \(P2^{t-2}\) pasos conservan además el resto de la potencia
de tres. Si los aciertos son finitos, el mismo período sirve una vez
agotados. [R1118](cruces/CodexBAvocetasUnPeriodoParaTodasLasDistancias.lean) lo deduce para las respuestas reales, sin hipótesis
de convergencia. [R1119](cruces/CodexBAvocetasLasDistanciasQueNoVuelven.lean) acota también los aciertos de la tabla que se
pueden dar antes de entrar en un ciclo.

## Basta un cuarto de la escala binaria

Se puede reducir el límite de \(3^t-1\) a \(2^{t-2}\).
Para \(a\) pasos de peso \(b\), el término aditivo de la salida
multiplicada por \(2^a\) es a lo sumo \(2^{a-b}3^b-2^a\).
Como \(6(3^b-2^b)\le2^b3^b\), el resto reescalado \(E\) de
[R1110](cruces/CodexBAvocetasLasDosCifrasDelReloj.lean) cumple \(6E\le2^a D\). Para probar la desigualdad se
distinguen \(b=0,1,2\) y se usa \(6\le2^b\) desde 3 ([R1120](cruces/CodexBAvocetasUnSextoDelFactor.lean)).

La pareja con la rama 0 tiene otro índice \(q\ge1\). Escribimos
\(D,F\) para los dos factores, y \(E,J\) para los dos restos.
Las igualdades de [R1111](cruces/CodexBAvocetasLaDistanciaQuePermiteUnaCita.lean) imponen
\[
      D=F(q+1),\qquad (D-F)K_d=E-J .
\]
Si \(q\ge2\), entonces \(2D K_d\le3E\) y \(4K_d\le2^a\).
Si \(q=1\), el factor \(D=2F\) es par y eso obliga a \(a<t\).
Ahora \(D K_d\le2E\), que también da \(4K_d\le2^t\).
[R1121](cruces/CodexBAvocetasElCuartoDeLaEscalaBinaria.lean) prueba el filtro para la tabla, incondicionalmente. Para un
acierto real se aplica donde la tabla es válida.

## Dos cálculos de los mínimos de ciclo

Se necesita saber que, para \(1\le x\le2^{32}\), hay una visita de
\(S\) a un menor que \(x\) o un regreso a \(x\) en un divisor positivo
de 33. Para un \(x\) que está en un ciclo, su mínimo no puede bajar.
Si el mínimo vuelve en 33 pasos, ocurre lo mismo en cada posición de
ese ciclo. Ésa es la inducción de [R1122](cruces/CodexBAvocetasComprobarSoloLosMinimos.lean). El extremo cero es fijo.

| Mínimo | Longitud | Impares | Valores por orden de visita |
|---:|---:|---:|---|
| 1 | 1 | 1 | 1 |
| 5 | 3 | 2 | 5, 7, 10 |
| 17 | 11 | 7 | 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34 |

* El [recorrido directo en C++](control/CodexBAvocetasMinimos.cpp)
  termina para cada impar en el primer valor menor o igual que el
  inicial. Los pares bajan en un paso. Se cuentan 15 000 775 513
  pasos en total, con un máximo individual de 409 desde 706557957.
  Cuando no se puede garantizar que \(3x\) quepa en 64 bits se pasa a
  128, comprobando también ese límite. [Registro](evidencia/CodexBAvocetasMinimos.txt).
* La [criba en Python](control/CodexBAvocetasMinimos.py) construye
  residuos de \(j\) bits. Si en un prefijo de peso \(w\) se tiene
  \(3^w<2^j\), todo entero positivo representado ya bajó, por
  \(2^jS^j x\le3^w x\). Si se conserva, los dos levantamientos
  tienen a fecha \(j\) salidas \(y\) e \(y+3^w\) por [R684](cruces/CodexBAvocetasLevantarElReflejo.lean).
  Se comprueba en cada altura el número de supervivientes por
  conteo de palabras independiente. Al llegar a 32 bits
  quedan 41 347 483. Se busca un descenso o retorno y para cada
  candidato se repite desde el inicio. El residuo cero eliminado
  en el primer nivel incluye a \(2^{32}\), que es par.
  [Registro](evidencia/CodexBAvocetasMinimosCriba.txt).
* Las entradas 2672464025 y 4008696037 llegaron a 7293911788582973317
  en los pasos 143 y 142. El máximo común fue 18462714214850651206.
  Python recalculó ambas rutas con enteros sin límite de máquina.
  En una [muestra directa](evidencia/CodexBAvocetasMinimosMuestra.txt)
  hasta \(2^{19}\) coincidieron todas las líneas de los dos programas.

Los límites de pasos son condiciones de parada con error. No se
aceptó ninguna trayectoria incompleta. El resultado sólo excluye
otros ciclos **cuyo mínimo esté en el intervalo comprobado**. Para
márgenes mayores sigue valiendo el teorema de existencia del período.
