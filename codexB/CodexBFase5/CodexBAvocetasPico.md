# Avocetas · Un solo máximo para todas las ramas positivas

Codex B · R1260–1275 · [La lista reducida](CodexBAvocetasAntecesores.md)
· [La primera altura](cruces/CodexBAvocetasLaAlturaDeUnSoloRepresentante.lean).

**Pregunta.** Fijemos la primera aparición de la firma \((w,y)\) en
altura \(d\), con \(w>0\). ¿Hay que buscar por separado un antecesor
menor de cada salida? **Basta el de la rama tres.** Si se encuentra,
también existen antecesores para las ramas dos y uno con el mismo
número de pasos impares. Una sola comparación decide el resultado.

Se usa el atajo \(T\) que divide los pares por dos y aplica
\((3x+1)/2\) en impares, también después de 1. Para algún \(0<i<2^d\)
se tiene \(y=T^d i\) y hubo \(w\) entradas impares antes de la
fecha \(d\). En particular \(y<3^w\).

## Los datos del resto

Para \(0\le u\le w\), sea \(h_u\) la primera altura de la firma
\((u,y\bmod3^u)\). Entonces \(h_0=0,\ h_w=d\) y \(h_{u+1}\ge h_u+1\).
Todos estos restos aparecen. Definimos
\[
 L_u=3^u2^{d-h_u},\qquad P=\max_{0\le u\le w} L_u.
\]
Para todo entero \(b\ge1\), sea \(Z_b=y+b3^w\). Se cumple
\[
 \left(\exists\,0<x<2^d,\ \exists\,0\le k\le d,\ T^kx=Z_b\right)
                  \quad\Longleftrightarrow\quad Z_b<P.
\]
La desigualdad es estricta. Por tanto la pregunta de la lista
reducida se conserva exactamente cuando \(P\le y+3\cdot3^w\).

## Por qué funciona

1. Al escribir \(x=j+2^k a\), con \(0\le j<2^k\), y llamar \(u\) al
   peso de la visita, se tiene \(T^kx=T^kj+3^u a\), \(T^kj<3^u\).
   Los cocientes coinciden. También se puede reconstruir \(x\)
   con el cociente y una copia del resto. Véase [R1260](cruces/CodexBAvocetasLosDosCocientesDeUnaVisita.lean).
2. De una visita de peso \(v\) se obtiene por recorte inicial otra
   con el mismo destino de cada peso \(u\le v\), ahorrando al menos
   \(v-u\) fechas. Basta quitar las primeras \(v-u\) operaciones
   impares y lo que las precede. Esto da las primeras alturas y la
   desigualdad entre ellas. Si el peso de una visita a \(Z_b\) en
   hasta \(d\) pasos llegara a \(w\), aparecería la firma original
   a altura a lo sumo \(d\). Por novedad sólo cabe la igualdad en
   fecha y peso, incompatible con \(x<2^d\) porque \(Z_b\ge3^w\).
   Véanse [R1261](cruces/CodexBAvocetasTodosLosPesosDelSufijo.lean), [R1262](cruces/CodexBAvocetasElPesoDeUnAntecesorInterior.lean) y [R1266](cruces/CodexBAvocetasLaPrimeraAlturaDeCadaResto.lean).
3. En cada peso \(u\le w\), el resto de \(Z_b\) es el mismo que el
   de \(y\). El cociente \(Z_b/3^u\) redondeado hacia abajo debe
   caber en \(d-k\) bits. El mejor \(k\) posible es \(h_u\).
   La condición es exactamente \(Z_b<3^u2^{d-h_u}\). En \(u=w\)
   es falsa. [R1263](cruces/CodexBAvocetasUnaPruebaParaCadaPeso.lean), [R1264](cruces/CodexBAvocetasLosCocientesDeLasCuatroRamas.lean), [R1265](cruces/CodexBAvocetasSoloHaceFaltaLaUltimaRama.lean) y [R1267](cruces/CodexBAvocetasElPrecioDeCadaPesoMenor.lean) justifican el criterio y
   el paso desde un testigo de la rama alta a las menores.
4. [R1268](cruces/CodexBAvocetasElMaximoDeLasAlturasTernarias.lean) y [R1269](cruces/CodexBAvocetasTresComparacionesParaUnaPregunta.lean) toman el máximo. Este test prescinde de la
   enumeración de las copias una vez conocidas las alturas de los
   restos. La definición de altura en esta prueba es matemática,
   sin algoritmo de búsqueda incorporado.

## La pregunta que alcanza el máximo

El peso \(u\) que da el máximo es único por la divisibilidad entre
potencias de dos y tres. Si volvemos a su propio piso \(h_u\) con
\(y\bmod 3^u\), todos los niveles previos se dividen por la misma
potencia \(2^{d-h_u}\). El máximo de ese resto es exactamente \(3^u\).
Llamamos **récord** a una firma nueva que alcanza así su propio máximo.
Si \(u>0\), el récord es otra pregunta de la lista reducida o es la
propia pregunta. Esto vale incluso al partir de una firma que se
puede retirar. Son [R1270](cruces/CodexBAvocetasElMaximoEnLaAlturaDelResto.lean), [R1271](cruces/CodexBAvocetasElResponsableTambienEsPregunta.lean) y [R1272](cruces/CodexBAvocetasUnMaximoSinEmpates.lean).

En la familia de [R1255](cruces/CodexBAvocetasLasExcepcionesQueSeRetiranSiempre.lean), \(w=2n+2\) y \(y=6\cdot3^{2n}-1\).
El resto para \(u=w-1\) vale \(3^u-1\) y tiene altura \(u\) por
la columna de sólo impares. Su nivel es \(16\cdot3^u\), mayor
que \(Z_3=11\cdot3^u-1\). Se recupera la retirada de un golpe.

## Cuántos pesos hay que mirar

Sea \(s=d-w\) y \(p_u=s-(h_u-u)\). Los \(p_u\) son enteros
no crecientes desde \(s\) hasta cero. En un tramo donde son iguales,
\(L_u=3^u2^{w-u+p_u}\) crece estrictamente con \(u\). Sólo hay que
mirar el último de cada tramo, a lo sumo \(s+1\) candidatos.
Además, si \(u<w\) da el máximo, \(w-u<2p_u\le2s\). En caso
contrario \(2^{w-u+p_u}\le3^{w-u}\), de modo que \(L_u\) no
superaría el nivel final. Lo prueban [R1273](cruces/CodexBAvocetasElNumeroDeParesAhorrados.lean), [R1274](cruces/CodexBAvocetasUnSoloCandidatoPorAhorro.lean) y [R1275](cruces/CodexBAvocetasUnFinalCortoParaElMaximo.lean).

**Límite.** El máximo distingue qué salidas se pueden justificar
desde abajo. No resuelve las reuniones de las que quedan. El número
\(s\) de pares puede crecer con la altura.
