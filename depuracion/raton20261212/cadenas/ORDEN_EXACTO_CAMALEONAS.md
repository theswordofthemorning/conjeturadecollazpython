# Camaleonas · El orden de los giros con pocas diferencias

[Camaleonas](../CAMALEONAS.md) · [Grupos de discrepancias](GRUPOS_CAMALEONAS.md) · [Desigualdad en Lean](OrdenExacto.lean) · [Cota con Rhin solo](../ciclos/RAIZ_CAMALEONAS.md)

**Si el período n crece, los únicos giros que pueden tener a lo sumo C log n diferencias son fracciones exactas de la vuelta con denominador acotado en función de C.** El mismo resultado vale para todas las fases y todos los giros a la vez. La constante que fija desde qué período se aplica depende de Evertse y aquí no se calcula.

## Enunciado

Usamos T(x)=x/2 para pares y (3x+1)/2 para impares. Sea x>0 entero en un ciclo que evita el 1, de período mínimo n. Para 0<h<n contamos

    s(h) = #{0≤i<n : Tⁱ(x) y Tⁱ⁺ʰ(x) tienen distinta paridad},
    r(h) = n/mcd(n,h),    α = log₂ 3,    L = ln n/ln α.

El orden r(h) es el primer entero t positivo con n divisor de th. No se promedia sobre h ni se asignan probabilidades a los ciclos. Para cada entero a≥2 fijamos R=3a² y una constante K de [la estimación aritmética de Evertse](GRUPOS_CAMALEONAS.md#por-qué-se-puede-dejar-crecer-el-número-de-tramos) para R términos y exponente 1/(8R). Usamos además [CotaRhin](../ciclos/GIROS_CAMALEONAS.md#mapa-índices-y-premisas). Ambas son premisas explícitas en Lean.

Si r(h)≥a, S≥82 y s(h)≤S, [orden](OrdenExacto.lean) prueba

    n ≤ Cₐ S² α^⌊S/a⌋,                                            (1)
    Cₐ = 60+4a+3(15+M(1,R,K)),
    M(d,R,K) = ⌊log₂ K⌋+1+R(3+2d(R+1)).

La demostración no utiliza la cobertura de Bařina. Con S=máx(82,s(h)), tomar logaritmos da L≤S/a+2 ln S/ln α+ln Cₐ/ln α. Para a fijo y n creciente, S debe crecer, luego S=s(h) desde cierto n. Si S≥aL basta esa cota. En el caso contrario ln S≤ln L+ln a. Se deduce

    s(h) ≥ aL − (2a/ln α) ln L − Oₐ(1).                          (2)

| Giros incluidos | a | R | Cota asintótica |
|---|---:|---:|---|
| Todos los propios | 2 | 12 | 2L−O(ln L) |
| Todos salvo la media vuelta | 3 | 27 | 3L−O(ln L) |
| Salvo la media vuelta y ambos tercios | 4 | 48 | 4L−O(ln L) |
| Orden al menos a, con a fijo | a | 3a² | aL−Oₐ(ln L) |

Los dos primeros casos tienen declaraciones separadas en Lean. El paso de (1) a (2) es escrito. El [término de raíz](../ciclos/RAIZ_CAMALEONAS.md) sigue siendo útil porque proporciona un umbral explícito con Rhin solo. Para la [cota numérica de 102](../ciclos/AJUSTE_CAMALEONAS.md) se usan Rhin y Bařina.

## Cuántos giros quedan

Sea c≥0 real fijo y tomemos a=máx(2,⌊c⌋+1). Por (2), para n suficientemente grande, s(h)≤cL exige r(h)<a. Como r(h)≥2, esto implica r(h)≤⌊c⌋ incluso cuando el conjunto es vacío. Cada r divisor de n aporta exactamente φ(r) giros de ese orden, porque h=(n/r)u con 1≤u<r y mcd(u,r)=1. En particular

    #{0<h<n : s(h)≤cL} ≤ Σ_{r∣n, 2≤r≤⌊c⌋} φ(r).

Por ejemplo, por debajo de 2,9L sólo puede quedar la media vuelta y por debajo de 3,9L pueden quedar además los dos giros de orden tres, h=n/3 y h=2n/3. La cuenta es una cota superior. No exige que tales giros existan ni que cumplan el umbral. Se complementa con la [cota efectiva de 17S²](../ciclos/ORDEN_CAMALEONAS.md).

Si r(h) tiende a infinito en una familia hipotética, s(h)/ln n también tiende a infinito. Para verlo se aplica (2) con cada a fijo por separado. Si el menor factor primo de n tiende a infinito, se obtiene esta conclusión para el mínimo sobre todos los giros propios. No se sustituye a por una función creciente de n en (2).

## Prueba de la desigualdad finita

**Primera aproximación.** Sea b un ancho en bits para dos entradas. Si siguen distintas al cabo de N pasos y discrepan a lo sumo k veces, [PlazoExacto](PlazoExacto.lean) da

    N+2(b+2) ≤ 3(b+2) α^k.

En b pasos tiene que haber una discrepancia si N≥b, pues dos enteros menores que 2^b de las mismas b paridades son iguales. Los dos valores siguientes son menores que 3^b. El nuevo ancho b′=⌊log₂(3^b)⌋+1 satisface 3b≤2b′ y b′+2≤α(b+2). Con esto se hace la inducción en k. Los dos bits adicionales permiten conservar la base exacta al redondear.

Usemos A=15(⌊log₂ n⌋+1)+⌊(a+1)/2⌋⌈65⌊S/2⌋/41⌉ y D=⌊3(A+2)α^⌊S/a⌋⌋+1. Por [RadioExacto](RadioExacto.lean), existen 1≤t<a y k entero con |th−kn|<D. De otro modo se podrían colocar a ventanas disjuntas de longitud D con sus inicios separados sucesivamente por h. Al centrar los inicios en el mínimo, [el cociente entre fases y la suma de ventanas](../ciclos/ORDEN_CAMALEONAS.md#cualquier-número-de-filas-y-cualquier-salto) dan una comparación desde A bits con a lo sumo ⌊S/a⌋ discrepancias. El plazo anterior contradice la elección de D.

**Segunda aproximación.** El [retorno corto](../ciclos/LocalizarGiro.lean) da 1≤v≤S y w entero con |vh−wn|<S². Se usan ⌊log₂ n⌋+1≤S por la [cota de período](../ciclos/CotasUniformes.lean) y S≥82. Si n>SD+aS², entonces |vk−tw|n<vD+tS²<n, luego vk=tw. Si v<t tomamos el segundo múltiplo. Si v≥t, el primero también tiene error <S². Existe así 1≤u<a con |uh−jn|<S² para algún entero j.

**Dónde importa el orden.** La hipótesis r(h)≥a obliga a que d=|uh−jn| sea positivo. Se tiene d<S²<n. Repetir u veces el giro, usar la desigualdad triangular de la distancia de Hamming e invertir el sentido si hace falta da s(d)≤u s(h)≤aS. [GiroMultiple](GiroMultiple.lean) y [CercaniaMovil](CercaniaMovil.lean) comprueban este paso. Sin la condición de orden podríamos obtener d=0, lo cual impediría aplicar la estimación de las dos fases distintas.

**Desde el mínimo.** Rhin da mínimo ≤n^15<2^(15S). Aplicamos la [cota de los grupos](GRUPOS_CAMALEONAS.md#dos-fases-de-la-misma-trayectoria) para comparar la órbita desde el mínimo con su desplazamiento d durante n pasos. Las fases siguen distintas por minimalidad del período. [OrdenMovil](OrdenMovil.lean) recoge los dos casos

    n ≤ SD+aS²,       o bien       n ≤ 3^(⌊aS/R⌋+1) (15S+M(S²,R,K)).

En el primero, A+2≤(17+a)S y se obtiene el factor 60+4a de (1). En el segundo, R=3a² implica 3⌊aS/R⌋≤⌊S/a⌋ y 3≤α³. Por tanto 3^(⌊aS/R⌋+1)≤3α^⌊S/a⌋. Además 15S+M(S²,R,K)≤(15+M(1,R,K))S². [EscalasMoviles](EscalasMoviles.lean) prueba ambos cálculos.

En orden fijo el desplazamiento corto puede desaparecer exactamente. La [comparación de tres tramos](DOBLES_CAMALEONAS.md) cubre este caso, incluida la media vuelta, y mejora la base de log₂ 3 a 7/5 con un factor S en vez de S². Siguen abiertas la exclusión de ciclos y la divergencia.

## Reproducción

Desde esta carpeta se pueden ejecutar el control independiente y la cadena de Lean 4.32.2 con Mathlib local ya preparada.

    python3 -B control_moviles.py --origenes 1024 --ancho 18 --pasos 32 --palabras 11
    sh comprobar_moviles.sh

El [script](comprobar_moviles.sh) usa por defecto una carpeta temporal vacía. Compila los módulos de ciclos necesarios y, para las copias, extrae las pruebas de `peso_le` y `peso_suma` y las definiciones de las fases y de lista válida. Compila íntegramente los módulos de la cadena de cortes. También admite como argumentos las carpetas de paquetes de Lake, de objetos de ciclos y de objetos del Ratón, en ese orden. El [registro de Lean](axiomas_moviles.txt) contiene los enunciados principales y las 22 consultas de axiomas de los 14 módulos nuevos.

El [control independiente](control_moviles.py) recorre 1024 orígenes y 18 desplazamientos a 32 pasos. Cuenta 540270 prefijos hasta antes de la primera reunión, incluido el vacío cuando se empieza con valores distintos. Comprueba 283129 discrepancias y 54780 subsumas no vacías de los primeros ocho pasos para x≤128 y d≤8. Para todas las palabras de longitud 2 a 11 contrasta los 36868 giros con sus 337752 múltiplos hasta el primer retorno exacto. Incluye palabras de período propio menor y las dos constantes. Son cuentas finitas sobre palabras y trayectorias, sin inferir que existan ciclos positivos no triviales. La [evidencia](evidencia_moviles.txt) tardó 2,73 s con 12480 KiB de máximo residente.

Ambas modalidades reprodujeron las consultas y los controles sin `sorryAx`. La compilación desde una carpeta vacía tardó 178,53 s y alcanzó 5114192 KiB de máximo residente por proceso. Con los módulos de ciclos y el Ratón completo ya compilados se tardó 35,41 s y se alcanzaron 2676092 KiB. Al repetir los módulos con `LEAN_NUM_THREADS=1 leanchecker --verbose`, los trece de la cadena principal tardaron 56,53 s y la identidad de [ImparMovil](ImparMovil.lean) otros 4,08 s. Es una segunda revisión con el mismo núcleo.
