# Gatas y Ratón · El techo exacto para una visita de cuatro pasos

14 de diciembre de 2026 · [Visita en todo el prefijo bajo 17n/2](VISITA_CUATRO.md) · [Recorrido](RECORRIDO.md)

## Enunciado

En los enteros positivos usamos T(x)=x/2 si x es par, T(x)=(3x+1)/2 si es impar, incluso tras alcanzar 1. Sean xⱼ=Tʲ(n), yⱼ=Tʲ(n+1), y pⱼ,qⱼ las cantidades respectivas de entradas impares en 0,…,j−1. Sea n>1 y R el primer retorno positivo con y_R=x_R+1 y p_R=q_R. Se exige xⱼ≥n hasta R inclusive. Sea M el máximo de ambos recorridos hasta R. Los enunciados son deterministas.

**Si 27M<256n+462, existe una visita de un menor antes del retorno.** En concreto, hay 0<i<R y 0<m<n con

    qᵢ=pᵢ+1,    yᵢ=3xᵢ+11,    xᵢ≡20 (mod 27),
    m=(16xᵢ−23)/27,    T⁴(m)=xᵢ,    256m+462≤27M.

[Franjas.Margen.visita](VisitaMargen.lean) lo demuestra en Lean. Se puede usar cualquier cota superior M y cualquier retorno positivo R en el enunciado formal. Para obtener el orden anterior al primero basta aplicarlo al primer retorno. El 462 de la cota sobre m es [óptimo en Lean](IgualdadMargen.lean).

El **ínfimo de M/n entre los retornos sin ninguna visita de hasta J pasos es 256/27** para cada 4≤J≤64. Incluimos cualquier igualdad Tʲ(m)=xᵢ con 0<m<n, 0≤i<R y 0≤j≤J. La desigualdad anterior excluye alcanzar el ínfimo. Se obtiene el mismo resultado si además se exige una primera fusión equilibrada en H posterior al retorno, extendiendo el suelo y el máximo hasta H y manteniendo las visitas antes de R. La [construcción](#aproximación-desde-arriba) que se acerca por arriba es escrita, con comprobación finita de los bloques.

Por tanto el menor contraejemplo a Collatz, si existe, tendría que evitar los retornos equilibrados o alcanzar 27M≥256n+462 hasta el primero. Si hubiera una fusión equilibrada bajo la desigualdad estricta, [la cota del 16](ALTURA_VECINAS.md) garantizaría un retorno anterior. Ni la existencia de retornos ni la altura necesaria se controlan aquí en general. Para la extensión a **todo el prefijo binario** se mantiene el [techo probado de 17n/2](VISITA_CUATRO.md).

## La cota sobre el visitante

La idea es variar el suelo auxiliar N mientras se conserva el mismo recorrido. Para 2≤n<600, el núcleo comprueba que antes de un retorno se pierde el suelo o se llega a 27M≥256n+462 en los primeros 22 pasos. Para n≥600 tomar

    N = 1 + ⌊(27M−462)/256⌋.

La [altura mínima hasta el retorno](RetornoBajo.lean) da 65536 M≥531441 n+2748341. Con la hipótesis superior resulta 500≤N≤n, 3n+1<4N y 27M<256N+462. El izquierdo sale impar por el suelo. En el primer paso n≤x₁<2N, p₁=1, q₁=0 y 3y₁=x₁+1.

Se usa Z=2+p−q. La nueva numeración permite dos impares de ventaja derecha. Si Z=0 ponemos c=y−9x, si Z=1 ponemos c=y−3x y para Z≥2 ponemos c=3^(Z−2)y−x. Se guarda también t=x mod 27. Al entrar en Z=0 desde Z=1 la distancia estaba en un impar d y pasa a (3d+1)/2, por lo que nunca es 1 ni 3 en esa entrada. Allí 9x<y y el marco fuerzan un paso izquierdo impar y derecho par. Se sale a Z=1 con distancia (c−3)/2. Una igualdad de sitios impediría un retorno posterior.

Para cada terna s=(Z,c,t) se usa una recta Lₛ(N). Desde el primer paso se mantiene **x<Lₛ(N)** hasta hallar la visita. La barrera de (3,1,t) es 2N y la de (2,1,t) es N. Esta última impide el retorno mientras se conserve la desigualdad. En la marca (1,11,20) la recta es (27N+23)/16 y se obtiene m<N. Como m es entero, se deduce 256m+462≤27M.

### Cómo se certifican las rectas

Desde el retorno se propagan hacia atrás los mínimos que harían posible llegar evitando la visita. Si la entrada izquierda es a y la hija tiene recta L, la recta candidata de la madre es el máximo de N y (2L−a)/3ᵃ. En la marca se exige en su lugar al menos (27N+23)/16. Se toma el mínimo entre opciones. Las ramas imposibles reciben el límite exterior deducido del techo. El [generador](control_margen.py) compara primero pendientes y después ordenadas. Esa elección se verifica por separado.

[Las 54 rectas distintas de las filas interiores](evidencia_margen.txt) se almacenan en [MargenDatos.lean](MargenDatos.lean) como 3888 Lₛ(N)+38880, con coeficientes naturales. En cada transición que requiere comparación el [núcleo](BarreraMargen.lean) verifica la pendiente y el valor en N=500 de

    3ᵃ L_madre(N) + a ≤ 2 L_hija(N).

Las otras transiciones usan el suelo, el techo, la propia marca o la imposibilidad de fusionarse antes del retorno. La parte finita revisa 0≤Z≤4, 1≤c≤54, los 27 restos y ambas paridades. Si c≥55 en esos niveles, se pasa a una distancia ≥26 con barrera exterior. Para Z≥5 se permanece fuera o se cruza a Z=4 por una mitad izquierda con distancia nueva al menos cinco. En esa frontera el nuevo sitio es menor que 5N y la barrera es al menos 5N. [PasoMargen.lean](PasoMargen.lean) cubre ambas colas sin límite de tiempo.

## La igualdad y la constante 462

[Franjas.Margen.Ejemplo.igualdad](IgualdadMargen.lean) comprueba, para

    n = 873301515008804598311682055398228461321335443859285928682286134647356387141508091,

que el máximo se alcanza en y₂₂₅ y el primer retorno equilibrado es R=263. La única visita desde un menor con j≤4 antes de R ocurre en i=237, j=4 y satisface 256m+462=27M. Se verifica por inversión completa incluso en i=0. [Los enteros completos](evidencia_aproximacion.txt) se obtienen también por una trayectoria directa de Python.

La constante se puede leer en los doce pasos entre el máximo y la visita. Si X=x₂₂₅, se tiene M=3X+20. La palabra 010111011100 da 4096x₂₃₇=2187X+7994. Al eliminar X y usar 27m+23=16x₂₃₇ queda exactamente la igualdad anterior. Esto fija la mejor ordenada con esos coeficientes en la desigualdad para m. No se afirma que 27M=256n+462 sea realizable sin visita.

## Aproximación desde arriba

Se construyen palabras del izquierdo. Toda palabra de R bits fija un único resto módulo 2ᴿ por la regla de paridades. Elegimos además n≡0 módulo 81, compatible por coprimalidad. A palabra fija tomamos n suficientemente grande en esa progresión. En cada fecha j las razones físicas tienden a las pendientes respectivas 3^pⱼ/2ʲ y 3^qⱼ/2ʲ.

Los bloques interiores parten de y=3x+20 y x mod 81 igual a 44 o 71. La columna del factor es el multiplicador de la pendiente izquierda, medido desde el principio del bloque. Las otras dos columnas se explican debajo.

| Bloque | Palabra izquierda | Factor | L | U |
|---|---|---:|---:|---:|
| Entrada | 1101101101011011 | 177147/65536 | 1 | 59049/8192 |
| A | 0101101101101011011 | 531441/524288 | 8/3 | 3 |
| B | 0101101101101011 | 59049/65536 | 8/3 | 3 |
| Puente | 011 | 9/8 | 9/4 | 3 |
| Salida | 01011101110010110110111011001011011010 | 94143178827/274877906944 | 256/81 | 3 |

La entrada parte de (n,n+1) y deja el resto 71. A y el puente dejan 71, B deja 44. La salida termina en el primer retorno, con un sitio izquierdo de pendiente mayor que uno si se entra por encima de 25/8. [El cálculo](control_aproximacion.py) comprueba los dos restos de entrada a cada bloque con T sobre enteros. Las distancias y diferencias de peso sólo dependen de la palabra y del estado de partida, por las transiciones anteriores.

Para cada fecha del bloque salvo su extremo final, sea S la pendiente izquierda relativa al comienzo. U es el máximo de las dos pendientes relativas. La cifra L es el máximo de G/S, donde G=3ᵃ/2ʲ recorre las ganancias de todas las inversas enteras de hasta cuatro pasos, incluida la inversa vacía. Las cuatro cifras ternarias bastan para listarlas porque cada inversión impar consume una. Si se entra con pendiente izquierda W>L respecto de n, cada posible origen invertido tiene razón límite respecto de n igual a WS/G>1. Quedan excluidos todos los menores para n suficientemente grande. Cuando W=L=1 en la entrada, los empates tienen pendiente uno y la comparación de constantes se comprueba en un representante. Todos esos orígenes son al menos n.

Tras la entrada, W está en (8/3,3). Llamemos A y B también a los factores respectivos. Elegir A si AW<3 y B en el resto de casos. Como A/B=9/8, se conserva el intervalo. Los bordes no ocurren por los exponentes de dos y tres. En coordenadas logarítmicas es una rotación de paso log A y período log(9/8), con razón irracional porque los vectores (12,19) y (2,3) no son proporcionales. La órbita es densa por la aproximación de una rotación irracional a vueltas enteras.

Se puede llegar a W arbitrariamente próximo a 2048/729 por arriba. Añadir el puente y la salida. Se entra a esta última con V=9W/8 arbitrariamente próximo a 256/81 por arriba. Todos los límites inferiores de la tabla quedan satisfechos, y el máximo de pendientes es 3V al entrar en la salida. Para cada palabra fija hay finitas comparaciones, por lo que la elección suficientemente grande de n funciona simultáneamente en todas. Así M/n se aproxima a 256/27 por arriba sin visita de hasta cuatro pasos.

### Si se exige también la fusión

Al retorno se puede añadir la palabra

    110110110101101101011101110010110110110110110011101101101101101001101

Son 69 pasos con 44 impares a cada lado. [El control](evidencia_aproximacion.txt) verifica la igualdad final y la ausencia de encuentro anterior en ese tramo. Medido en unidades de V, el mínimo izquierdo desde R es mayor que 1/3 y el máximo de los dos es menor que 3. Como V>3, la prolongación mantiene el suelo y deja intacto el pico para levantamientos suficientemente grandes. Se fija la palabra completa antes de escoger n. Un encuentro previo a R impediría el retorno por determinismo. En la prolongación la condición de encuentro a igual peso es invariante al levantar y cualquier igualdad física anterior conservaría la diferencia de pesos hasta H.

## Por qué el mismo límite resiste hasta 64 pasos

Tomar ahora n≡0 módulo 3⁴³. Se conserva todo lo anterior. Para cada bloque se usa como cota C de la ganancia inversa permitida el producto de su pendiente local S por el mínimo de entrada. Usamos 1 al inicio, 8/3 en A, B y el puente, y 256/81 en la salida. Se verifica 1≤C<10. Una inversión con a pasos impares y j pasos totales tiene G=3ᵃ/2ʲ.

1. Para cada origen menor que llega antes de R, elegir su primera fecha de reunión en el izquierdo. Si i y j son positivos y los pasos finales coinciden en paridad, la inyectividad de esa rama daría una reunión un paso antes. Basta revisar las inversiones que empiezan por la otra rama y el caso j=0. En i=0 se prueban ambas. Todas las palabras que preceden a otro bloque acaban en 1.
2. Se propagan los restos de x módulo 3⁴³ desde la entrada por todas las concatenaciones de A y B hasta cerrar el conjunto. Hay 24 restos interiores y 23 tras el puente. El cálculo admite incluso órdenes de los bloques que la rotación no usa. Dos valores con el mismo resto admiten las mismas inversiones hasta gastar esas 43 cifras. Con 43 impares y j≤64 ya se tendría G≥3⁴³/2⁶⁴>10. El control detectaría la violación antes de necesitar otra cifra.
3. En una rama con j pasos y a impares, la mayor ganancia futura se acota por 3^(a+64−j)/2⁶⁴. Se puede interrumpir esa rama si ni siquiera llega a C. [El programa](control_presupuesto.py) usa una comparación entera conservadora y mantiene los empates. [El resultado](evidencia_presupuesto.txt) cubre 850 casos y 27 186 509 nodos. En todos se tiene G≤C. Al inicio se comprueba además el término constante de los empates con un representante. En las demás entradas, la desigualdad estricta para W o V da el margen necesario.

Por tanto la construcción por arriba excluye también las visitas hasta 64 pasos. En la salida el único empate para una visita nueva es en la fecha local 12, con j=4 y a=3, y da 27m+23=16xᵢ. Hay finitas comparaciones en el bloque final para los 23 restos. Se puede pues elegir V ligeramente por **debajo** de 256/81 y mayor que 25/8 de manera que todos los demás cocientes G/S sigan siendo menores que V. La misma rotación permite esta aproximación. En levantamientos suficientemente grandes ese único origen pasa a ser menor que n y la identidad de doce pasos da 256m+462=27M. El pico sigue en el inicio de la salida por la desigualdad estricta del resto de las pendientes respecto de 3V. Se obtiene así la optimalidad de la ordenada para 4≤J≤64 incluso con fusión posterior. Las reuniones heredadas del mismo origen pueden tener otros relojes.

El argumento por bloques y el control de inversas son escritos y computacionales. Las [visitas de un paso](UN_PASO.md) completan los presupuestos de uno a tres y distinguen la búsqueda hasta la fusión. El límite para presupuestos arbitrarios queda abierto.

## Verificación

Desde esta carpeta en Bash, después de [compilar las dependencias de la visita](VISITA_CUATRO.md#reproducción) con el mismo `LEAN_PATH`,

```bash
set -eo pipefail
python3 -B control_margen.py --salida "$LEAN_PATH/MargenDatos.lean" | diff -u evidencia_margen.txt -
diff -u MargenDatos.lean "$LEAN_PATH/MargenDatos.lean"
python3 -B control_aproximacion.py --vueltas 11 | diff -u evidencia_aproximacion.txt -
python3 -B control_presupuesto.py --pasos 64 | diff -u evidencia_presupuesto.txt -
for m in MargenDatos BarreraMargen PasoMargen VisitaMargen IgualdadMargen
do
    lean -R .. -o "$LEAN_PATH/$m.olean" "$m.lean"
done
```

Lean 4.32.2 comprueba las desigualdades de la tabla en el núcleo. Los resultados finales usan sólo propext, Classical.choice y Quot.sound. La aproximación por rotación y la identificación del ínfimo son argumentos escritos.
