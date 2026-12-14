# Camaleonas · Dónde pueden estar los giros con pocas diferencias

[Camaleonas](../CAMALEONAS.md) · [Base de los giros](GIROS_CAMALEONAS.md) · [Resultados en Lean](CotasUniformes.lean) · [Tabla por orden](TablaOrden.lean) · [Proporciones](DensidadGiros.lean) · [Evidencia](evidencia_orden.txt)

**Si un giro propio difiere de la palabra de paridades en 100 sitios o menos, su desplazamiento está a lo sumo a 5264 pasos de uno de los extremos de la vuelta.** En ese caso el período n satisface 2^57≤n<2^79. Además, para cualquier entero S≥0 hay a lo sumo 17S² giros propios con hasta S diferencias, cualquiera que sea el período.

La [continuación por pesos](PESO_CAMALEONAS.md) usa este límite de 5264 para reducir el intervalo a 6–26 pasos y elevar la distancia mínima de Hamming a 94. El [ajuste por descenso](AJUSTE_CAMALEONAS.md) la eleva finalmente a 102 y descarta todos los giros de hasta cien diferencias.

La [cota para S variable](RAIZ_CAMALEONAS.md) usa dos de estas aproximaciones para obtener d≤S² o n≤49 S²(4/3)^S siempre que S≥82 y haya a lo sumo S diferencias.

Los [giros de orden acotado](../cadenas/ORDEN_EXACTO_CAMALEONAS.md) son los únicos que pueden tener O(ln n) discrepancias, con las premisas de Rhin y Evertse. Para S proporcional a ln n, el número de giros así queda acotado independientemente de n, sin un umbral efectivo.

## Dominio y unidades

Se usa el atajo T(x)=x/2 en los pares y (3x+1)/2 en los impares. Sea xᵢ=T^i(x) un ciclo de enteros positivos que nunca llega a 1, de período mínimo n≥2. Se lee una paridad por entrada. Los índices se toman módulo n. Para el giro h se definen

    wᵢ = xᵢ mod 2,       s(h) = #{0≤i<n : wᵢ≠wᵢ₊ₕ},
    A(S) = {1≤h<n : s(h)≤S}.

Los resultados son deterministas y valen desde cualquier fase. La proporción de giros se calcula con el uniforme sobre los n−1 desplazamientos propios de este único ciclo. No se muestrean enteros iniciales ni se presupone azar en sus cifras.

Las conclusiones numéricas usan las [dos premisas de la nota base](GIROS_CAMALEONAS.md#mapa-índices-y-premisas). La verificación hasta 2^71 da el piso M=2^71 y la desigualdad homogénea de Rhin permite acotar el mínimo m por n^15. Lean las recibe explícitamente como `Verificacion71` y `CotaRhin`. La parte combinatoria y los plazos desde una altura dada prescinden de ambas. Siguen abiertos los ciclos con suficientes discrepancias y la divergencia.

## Cuántos giros pueden ser cercanos

Los [resultados uniformes](CotasUniformes.lean) dan |A(S)|≤17S². Por ejemplo, si se ordenan las n−1 distancias de menor a mayor y la j-ésima es sⱼ, entonces j≤17sⱼ². En particular, a lo largo de cualquier familia hipotética con n creciente y S=o(√n), la proporción de giros de distancia a lo sumo S tiende a cero.

Las [proporciones verificadas en Lean](DensidadGiros.lean) dan además límites explícitos sin conocer el período. La columna derecha se aplica si hay al menos un giro propio de la distancia indicada.

| S | Fracción de giros propios de distancia ≤S | Período mínimo exigido |
|---:|---:|---:|
| 100 | <1/1.000.000.000.000 | 2^57 |
| 1000 | <1/3.700.000.000 | 2^53 |
| 10000 | <1/420.000 | 2^46 |
| 65536 | <1/640 | 2^42 |
| 200000 | <1/2 | 2^37 |

La última fila tiene una comparación sencilla. Si hay q impares y q≥n/2, la suma de todas las distancias es 2q(n−q) y cada una es a lo sumo 2(n−q). Sólo con esas dos cifras se puede forzar una fracción grande de distancias grandes cuando q y n−q son proporcionales a n. El interés del conteo por alturas es acotar cuántos giros quedan en el extremo pequeño, incluso con independencia de n.

### Una doble cuenta

Fijamos un giro h de distancia s y un entero R con 3^⌊s/2⌋≤2^R. Se puede tomar R=R(s)=⌈65⌊s/2⌋/41⌉. Para cada fase se cumple xᵢ₊ₕ+1≤3^(s/2)(xᵢ+1) y la razón inversa también está acotada. Si xᵢ<2^B, las dos fases están por debajo de 2^(B+R). No pueden coincidir en las B+R paridades siguientes, pues eso las haría iguales por divisibilidad entre 2^(B+R).

Al sumar las diferencias en todos los tramos circulares de longitud B+R, cada diferencia de la vuelta aparece B+R veces. Esto vale incluso si un tramo recorre varias vueltas. Así se obtiene

    #{i<n : xᵢ<2^B} ≤ (B+R)s.                                      (1)

Más generalmente, [cantidad_bajas](CantidadGiros.lean) da el mismo lado izquierdo multiplicado por t+1 y el derecho F(B+R,t)s. Aquí F(B,t) es la suma de B₀,…,Bₜ, con B₀=B y Bᵢ₊₁=⌈65Bᵢ/41⌉. Es el [plazo que obliga a consumir más de t diferencias](PlazoDesacuerdos.lean).

Tomemos x=m y m<2^b. Cada giro i con s(i)≤S da xᵢ<2^(b+R(S)). Esto incluye i=0. Si A(S) no está vacío, usamos uno de sus elementos como giro h en (1). Resulta

    |A(S)|+1 ≤ (b+2R(S))S.                                        (2)

La invariancia de A(S) al pasar al mínimo se comprueba en [mismos_giros](CantidadGiros.lean).

### Acotar n por debajo

Supongamos s≤S. Para q impares, escribimos Δ=n log 2−q log 3. Por [la identidad del producto](ProductoVuelta.lean), Δ es la suma de log(1+1/(3xᵢ)) sobre las entradas impares y es positiva. En la escala 3M, cada entrada menor que 2^130 aporta como máximo uno, y cada entrada mayor o igual aporta a lo sumo 2^(−59). Con (1), [brecha_por_giro](PeriodoGiro.lean) da

    3MΔ ≤ (130+R(S))S + n/2^59.                                    (3)

En las ocho [escalas](EscalasGiro.lean) se comprueba que si n<2^L, entonces Δ≥δ y 3Mδ≥(130+R(S))S+1. La cota de Δ usa dos fracciones vecinas de determinante uno, como en la [prueba base](SepararVueltas.lean). Dado que L≤59, esto contradice (3). Con m≥M explícito, estas implicaciones no dependen de Rhin.

| S hasta | L | δ si n<2^L |
|---:|---:|---:|
| 500 | 57 | 38/10^18 |
| 730 | 56 | 74/10^18 |
| 1280 | 53 | 21/10^17 |
| 6000 | 49 | 42/10^16 |
| 10240 | 46 | 12/10^15 |
| 24000 | 44 | 65/10^15 |
| 69000 | 42 | 54/10^14 |
| 220000 | 37 | 55/10^13 |

Con Rhin se usa b=15(⌊log₂ n⌋+1). Para cada fracción 1/D de la primera tabla se verifica D(15(L+1)+2R(S))S<2^L. Aumentar L en uno a lo sumo duplica el lado izquierdo. Por inducción hasta ⌊log₂ n⌋ y por (2), D|A(S)|<n−1. Si A(S) es vacío el resultado es inmediato.

### Eliminar n del conteo

Por [los 82 desacuerdos](GirosPropios.lean), A(S) es vacío para S<82. Para S≥82, un solo giro de distancia ≤S obliga a n<2^(S−15). La razón es que

    B = 15(S−15+1)+S,        F(B,S)+B+32 < 2^(S−15).

El caso base S=82 se decide en el núcleo de Lean. Al aumentar S en uno, B sube a B+16 y el ancho siguiente a ese nuevo valor es ≤2B. Entonces F(B+16,S+1)≤B+16+2F(B,S). Al agregar B+16+32, se obtiene a lo sumo el doble de la expresión previa. El [plazo general por escalas](PlazoGiros.lean) excluye n≥2^(S−15), pues 3^⌊S/2⌋≤2^S. En (2) queda b≤15(S−15) y R(S)≤S. Se sigue |A(S)|≤17S².

## Cualquier número de filas y cualquier salto

Sea n=gr y h=gu con 0<u<r y mcd(r,u)=1. Se obtiene siempre tomando g=mcd(n,h). El orden r del giro es el número de saltos de h para regresar a la fase inicial. La vuelta se reparte en r filas de g pasos. Se comparan las filas j y j+u módulo r. Aunque el salto no sea de una fila, cada posición de la vuelta interviene como origen una sola vez.

[plazo_orden](OrdenGiro.lean) demuestra para todos los órdenes, desde m<2^b,

    g < F(b+⌈r/2⌉R(s), ⌊s/r⌋).                                   (4)

La [prueba de separación](VentanasGiro.lean) cubre una situación más general. Para 1≤a y D≤n elegimos a tramos de D pasos cuyos inicios sucesivos distan h. Son disjuntos cuando cada t con 1≤t<a cumple

    D ≤ (th mod n) ≤ n−D.

La aplicación (i,j)↦(ih+j) mod n es entonces inyectiva para 0≤i<a y 0≤j<D. Basta trasladar simultáneamente todos los tramos para que el inicio de índice ⌊a/2⌋ esté en el mínimo. Consideramos también el inicio siguiente al último para comparar el último par. Cada uno de los a+1 valores dista a lo sumo ⌈a/2⌉ saltos del mínimo. Al recorrer la cadena en uno u otro sentido las razones multiplican el límite de altura por 2^R(s) a lo sumo en cada salto. Por disjunción, la suma de las a distancias es ≤s. Alguna pareja consume a lo sumo ⌊s/a⌋ diferencias, incluyendo la posibilidad de cero. El plazo aplicado a esa pareja da

    D < F(b+⌈a/2⌉R(s), ⌊s/a⌋).                                   (5)

El caso a=r, D=g cumple la separación por coprimalidad y da (4). El argumento no requiere que el mínimo sea una de las dos fases de la pareja elegida.

### Cotas por orden

En cada fila, **si r≤A, la distancia s es al menos rT**. Se puede usar la primera fila aplicable. El factor vale para la suma de las diferencias de las r parejas. No afirma que cada pareja tenga T diferencias.

| A | T | L | A | T | L |
|---:|---:|---:|---:|---:|---:|
| 4 | 66 | 57 | 64 | 39 | 49 |
| 5 | 65 | 57 | 128 | 35 | 49 |
| 6 | 64 | 57 | 160 | 33 | 49 |
| 8 | 62 | 57 | 256 | 26 | 46 |
| 10 | 60 | 56 | 512 | 20 | 46 |
| 12 | 59 | 56 | 1024 | 15 | 44 |
| 16 | 53 | 53 | 2048 | 11 | 44 |
| 20 | 52 | 53 | 4096 | 6 | 42 |
| 24 | 51 | 53 | 8192 | 3 | 42 |
| 32 | 43 | 49 | 16384 | 1 | 44 |

Por ejemplo, todo cuarto de vuelta de orden cuatro exige al menos 264 diferencias. Los saltos de uno o dos quintos de vuelta exigen al menos 325, o 326 por paridad. Las [mitades](MEDIA_CAMALEONAS.md) y los [tercios](TERCIOS_CAMALEONAS.md) conservan sus cotas específicas de 164 y 238. Más allá de la tabla sigue valiendo (4).

Para verificar cada fila de [tabla_orden](TablaOrden.lean), supongamos s<rT y pongamos S=AT−1. La escala indicada da n≥2^L. Se comprueba la desigualdad entera

    A·F(15(L+1)+⌈A/2⌉R(S),T−1) < 2^L.

Por duplicación se conserva al llegar hasta ⌊log₂ n⌋. Como ⌊s/r⌋≤T−1, (4) implicaría n=gr<2^⌊log₂ n⌋. Esta es la contradicción formalizada en [por_orden](CotaOrden.lean).

## Dónde quedan los desplazamientos con pocas diferencias

Sea s(h)≤S con S≥1. Definimos b=15(⌊log₂ n⌋+1) y

    P(a) = F(b+⌈a/2⌉R(S), ⌊S/a⌋),       C = P(S+1) = b+⌈(S+1)/2⌉R(S).

Para todo a≥2 hay enteros t,k con 1≤t<a y |th−kn|<P(a). En efecto, si no los hubiera, se cumpliría la separación de (5) con D=P(a), lo que es imposible. En particular, [retorno_corto](LocalizarGiro.lean) produce 1≤v≤S y |vh−wn|<C. Sólo se requiere Rhin para este argumento.

La primera aproximación puede tener un denominador pequeño y la segunda un error pequeño. Para conservar las dos ventajas, [localizar](FraccionesGiro.lean) comprueba en los casos de la tabla que

    2S·P(a)<n,       2a·C<n.

Basta verificarlas en la escala inicial L y aplicar la misma duplicación. Se sigue n·|vk−tw|<vP(a)+tC<n, de modo que vk=tw. Si v<a usamos directamente el segundo par. En otro caso t<v y |th−kn|=(t/v)|vh−wn|<C.

Por tanto **algún t entre 1 y el máximo de la tabla satisface |th−kn|<b+c**. La unidad es el paso del atajo. La distancia de h a kn/t queda por debajo de (b+c)/t.

| S | t máximo | c | L |
|---:|---:|---:|---:|
| 82 | 1 | 2730 | 57 |
| 100 | 1 | 4080 | 57 |
| 160 | 2 | 10287 | 57 |
| 200 | 3 | 16059 | 57 |
| 236 | 4 | 22372 | 57 |
| 262 | 4 | 27456 | 57 |
| 500 | 9 | 99647 | 57 |
| 1000 | 23 | 397293 | 53 |
| 5000 | 208 | 9913964 | 49 |
| 10000 | 714 | 39642927 | 46 |

Para S=100 se usa además F(15·80+100,100)<2^79. El [resultado combinado](CotasUniformes.lean) es

    s(h)≤100   ⇒   2^57≤n<2^79,    min(h,n−h)<15·79+4080=5265.

Para cualquier n quedan a lo sumo 10528 índices candidatos. Los dos extremos representan giros inversos con la misma distancia. Por simetría basta estudiar h=1,…,5264, todavía con longitudes de vuelta enormes y con el origen desconocido. Esta última reducción de la lista es una consecuencia escrita de la desigualdad de Lean.

## Comprobación

Desde esta carpeta, el [control independiente](control_orden.py) se ejecuta con

    python3 -B control_orden.py --terminos 320 --longitud 13 --circulo 64

Las ocho cotas para Δ se comprueban con fracciones y la serie independiente de [control_giros.py](control_giros.py). Se contrastan los radios, las proporciones y las veinte filas numéricas con enteros. Para 2≤n≤64 se comparan los huecos de los inicios ordenados con los residuos de los múltiplos, desde un tramo hasta el primer inicio repetido. Se cuentan 67206 familias y 2016 cubiertas exactas.

Se prueban además los 12282 giros propios de 1131 ciclos racionales positivos primitivos de períodos de 2 a 13. Se usa un representante por rotación y el numerador z sobre denominador impar d, con paso impar (3z+d)/2. Se comprueban el doble conteo, incluidas longitudes cero y n+1, y 130154 selecciones centradas. Son ensayos de las identidades y plazos. Las conclusiones con el piso 2^71 son para ciclos enteros. La [salida](evidencia_orden.txt) tardó 1,99 s con 13788 KiB de máximo residente.

El [script común](comprobar_giros.sh) utiliza las [dependencias de la prueba base](GIROS_CAMALEONAS.md#reproducir-la-prueba).

    sh comprobar_giros.sh

Antes de añadir el control de pesos, con Lean 4.32.2 y Mathlib ya preparada, la ejecución limpia duró 110,04 s y GNU time indicó 2700160 KiB de máximo residente por proceso. Se compilaron los cuatro módulos de base y los 34 de esta carpeta en un directorio temporal vacío. Se reprodujeron los cuatro controles de Python y las [130 consultas de axiomas](axiomas_giros.txt), 115 de esta carpeta, sin `sorryAx`. Los valores de S ensayados en Python son finitos. La inducción en S y las implicaciones universales las comprueba Lean con las hipótesis declaradas.

El siguiente problema es aprovechar que un desplazamiento cercano al extremo compara la palabra con ella misma a pocos pasos de distancia. Entre dos diferencias sucesivas se repite entonces un bloque corto. Falta acotar la concatenación de esos bloques, con el valor de entrada que hereda cada uno.
