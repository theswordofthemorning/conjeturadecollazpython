# Camaleonas · Cada giro propio difiere en al menos 94 sitios

[Camaleonas](../CAMALEONAS.md) · [Cota anterior por orden](ORDEN_CAMALEONAS.md) · [Resultado en Lean](NoventaCuatro.lean) · [Tabla certificada](TablaRetorno.lean) · [Reproducción](comprobar_giros.sh) · [Axiomas](axiomas_giros.txt)

El [peso exacto de llegada](CIERRE_CAMALEONAS.md) eleva esta cota intermedia a 100 diferencias. El [ajuste por descenso](AJUSTE_CAMALEONAS.md) alcanza 102.

Se usa el atajo T(x)=x/2 en los pares y (3x+1)/2 en los impares. Sea x un entero positivo en un ciclo de período mínimo n≥2 que nunca llega a 1. Ponemos wᵢ=Tⁱ(x) mod 2 y leemos los índices módulo n. Para 0<h<n, sea s(h) el número de índices 0≤i<n con wᵢ≠wᵢ₊ₕ. La distancia al extremo más próximo es d=min(h,n−h), en pasos del atajo.

**Se tiene s(h)≥94 para todo giro propio.** Si s(h)=94, sólo quedan nueve distancias d. Cada fila da una condición necesaria. Que una distancia figure en ella no implica que exista un ciclo.

| Cota para s(h) | d posibles tras el primer cálculo | d que quedan al usar también el cierre |
|---:|:---|:---|
| ≤86 | ninguno | ninguno |
| ≤88 | 13–29 y 32 | ninguno |
| ≤90 | 10–37, 39 y 40 | ninguno |
| ≤92 | 8–48 | ninguno |
| ≤94 | 7–54 y 56 | 8–16 |
| ≤96 | 7–62 y 65 | 8–19 |
| ≤98 | 6–67, 69 y 70 | 7–23 |
| ≤100 | 6–75 y 78 | 6–26 |

La deducción es determinista. Lean toma como premisas [la verificación de Bařina por debajo de 2^71 y la cota homogénea de Rhin](GIROS_CAMALEONAS.md#mapa-índices-y-premisas). No se ha repetido esa verificación ni formalizado Rhin aquí. Tampoco se usa abc ni la hipótesis LBH. La periodicidad permite conocer la altura final de una vuelta. Este dato falta en trayectorias divergentes.

## Qué cambia al correr una ventana

Supongamos s(h)≤100. Por [la reducción según el orden](ORDEN_CAMALEONAS.md), d≤5264 y 2^57≤n<2^79. El giro inverso tiene la misma distancia de Hamming. Comenzamos en la fase u situada d pasos antes del mínimo m de la vuelta. Escribimos xᵢ=Tⁱ(u), de modo que x_d=m. Por las premisas externas, M=2^71≤m≤n^15<2^1185. El [cambio de origen y orientación](OchentaOcho.lean) conserva s.

El peso pᵢ cuenta los impares en xᵢ,…,xᵢ₊d₋₁. El cambio pᵢ₊₁−pᵢ es la paridad entrante menos la saliente. Vale cero en una coincidencia y ±1 en un desacuerdo. En particular s es par. Como x_d≤u y Tᵈ(u)≥3^p₀·u/2^d, se tiene p₀=pₙ≤Q=⌊631d/1000⌋.

En bits, con logaritmos en base dos, usamos la [altura móvil](AlturaMovil.lean)

    Hᵢ = 1 + d + (1/d) Σ_{j=0}^{d−1} log₂ xᵢ₊ⱼ,
    Hᵢ₊₁ − Hᵢ = (log₂ xᵢ₊d − log₂ xᵢ)/d.

Un paso cambia el logaritmo a lo sumo en un bit porque x/2≤T(x)≤2x. Por tanto Hᵢ domina 1 más el logaritmo de ambos extremos. Si m<2^b, entonces H₀=Hₙ≤b+2d+1.

Cortamos justo después de cada desacuerdo. Un tramo de L pasos incluye el último paso discrepante, si lo hay. Sus primeras L−1 coincidencias implican 2^(L−1)∣(xᵢ−xᵢ₊d). Las fases son distintas, así que L≤Hᵢ. El peso de partida p es constante para los L incrementos de altura. La suma de los errores logarítmicos naturales en d pasos está entre 0 y d/(3M). Si p=0 el incremento es exactamente −1. Si p≥1 usamos log 3+5264/(3M)<(317/200) log 2. Resulta

    p log₂(3)/d ≤ 1+Hⱼ₊₁−Hⱼ ≤ 317p/(200d),
    Hᵢ₊L ≤ R(p) Hᵢ,             R(p)=max(1,317p/(200d)).

La [prueba del tramo](PesoVentana.lean) incluye el último paso antes del corte. Dos tramos adyacentes tienen pesos diferentes. Al menos uno tiene peso ≤d−1.

## Primera cota por parejas

Con un presupuesto de 2P desacuerdos, después de i de ellos quedan a lo sumo r=2P−i. Desde ambos extremos se obtiene p≤min(d,Q+min(i,r)). Sea Aᵢ el valor de R en este techo. Tomamos Bᵢ=min(Aᵢ Aᵢ₊₁,R(d) R(d−1)).

Medimos el coeficiente de duración en milésimas de la altura inicial. Si quedan 2k desacuerdos permitidos, sumamos el primer tramo, el segundo y el resto multiplicado por el producto de sus dos factores. Así

    F₀ = 1000,
    Fₖ = 1000 + ⌈1000 Aᵢ + Bᵢ Fₖ₋₁⌉,     i=2P−2k,
    1000 n ≤ (b+2d+1) F(P).

Los casos de cero o un corte antes del final están en [TramosPeso](TramosPeso.lean). Para d≥128 se usa una sola fila de la [recurrencia](PrecioParejas.lean). En esa fila se sustituye Q/d por 81/128, se divide el incremento de peso por 128, se omite la mejora del segundo factor y se usa d≤5264 en la altura inicial. Son cotas por exceso, justificadas en [FactoresPareja](FactoresPareja.lean) y [PresupuestoPeso](PresupuestoPeso.lean). La [primera tabla](TablasPeso.lean) y [su aplicación](OchentaOcho.lean) dan s≥88 y d≤78 cuando s≤100.

## La altura final limita la duración

Ponemos e=max(0,d−48). Si el peso llega a p>r+e, ya no podrá bajar a cero. Cada nuevo desacuerdo reduce el saldo en uno y reduce el peso a lo sumo en uno. También r+1≤48 y (r+1)d≤48p. Para d>48 esto último se sigue de (r+1)(d−48)≤48(d−48).

Por 2^48≤3^32, cada paso de este tramo cumple 32(1+Hⱼ₊₁−Hⱼ)≥min(32,r+1). Sumamos y usamos L≤Hᵢ. Así se obtiene el [control en sentido inverso](RetornoPeso.lean)

    min(32,r+1) Hᵢ ≤ 32 Hᵢ₊L.

Todas las operaciones sobre T se hacen hacia delante. Sólo se lee la desigualdad desde la altura de llegada. Con G₀=1 y Gₖ=⌈32 Gₖ₋₁/min(32,k)⌉, la [inducción sobre el saldo](ColaPositiva.lean) limita lo que resta de la vuelta a

    (r+1) Gᵣ₊₁ Hₙ ≤ 48 G₄₈ Hₙ = C Hₙ,    C=266638575961584.

Para evitar contar dos veces el tramo final, restamos C Hₙ una sola vez de la duración total. En cuanto p>r+e, la duración restante menos C Hₙ es ≤0. Antes de llegar a ese punto podemos usar p≤min(d,Q+i,r+e). Se [recalculan Aᵢ y Bᵢ](PrecioRetorno.lean) con ese techo. Con la misma recurrencia, ahora de valor F′, y la vuelta Hₙ=H₀, [DuracionRetorno](DuracionRetorno.lean) prueba

    1000 n ≤ (b+2d+1)(F′(P)+1000 C).

La [segunda tabla](TablaRetorno.lean) evalúa 1≤d≤78 y 46≤P≤50 por reducción del núcleo de Lean. Las tres exclusiones para s≤86,88,90 también se deducen de la exclusión para s≤92.

## Dos comparaciones de período

En ambas tablas se usa primero b=1185. Si la cota superior da n<2^65, se puede volver a calcular con b=80. Si entonces resulta n<N=630118245525664765, se descarta la fila. Las dos justificaciones están en [PisoPeso](PisoPeso.lean).

1. Escribimos Δ=n log 2−q log 3 con logaritmos naturales y q impares en la vuelta. Si n<2^65, las [bandas para Δ](SepararVueltas.lean) dan Δ≥25/10^21. Supongamos m≥2^80. Con 3^50≤2^80, desde cada fase baja xᵢ<2^130 la otra fase es menor que 2^210. En los siguientes 210 pasos debe haber un desacuerdo. Cada uno cubre a lo sumo 210 inicios, así que hay a lo sumo 21000 fases bajas. Al sumar los errores se obtiene 3·2^80 Δ≤21000+n/2^50, imposible. Luego m<2^80.
2. Si n<N, entonces Δ≥17/10^19. Con el [plazo por desacuerdos](PlazoDesacuerdos.lean) D(B,t) de la prueba base, D(210,60)+max(D(210,50),2D(210,39))<2^57≤n. Al cortar en un índice bajo, la cantidad de desacuerdos anteriores queda entre 0 y 39 o entre 61 y 100. En el segundo grupo se resta 60. El [argumento con dos cortes](Pliegue.lean) garantiza que dos índices bajos con la misma etiqueta distan menos de 210 pasos. Hay a lo sumo 41 etiquetas. En cada grupo caben 70 triples con [cargo máximo 19 por triple](GIROS_CAMALEONAS.md#la-suma-que-impide-cerrar-la-vuelta). Se tendría 27M Δ≤41·70·19+9n/2^59, también imposible.

Para s≤92, el mayor límite entero de la segunda comparación con b=80 es 501879429971660179, en d=13. Queda por debajo de N. La paridad de s excluye también 93. Con s≤94, el mismo cálculo permite hasta 1126215972522270304. La continuación aprovecha que el peso final coincide exactamente con el inicial. En particular, si p+p₀>r, el recorrido restante no puede visitar el peso cero y regresar a p₀ con ese saldo. El [cálculo con el peso final](CIERRE_CAMALEONAS.md) cuantifica esa mejora.

## Reproducción y límites

Desde esta carpeta, con las [dependencias de la prueba base](GIROS_CAMALEONAS.md#reproducir-la-prueba), se pueden ejecutar los dos controles nuevos o repetir toda la verificación.

    python3 -B control_peso.py --terminos 320 --longitud 13
    python3 -B control_retorno.py --limite 78
    sh comprobar_giros.sh

El [primer control](control_peso.py) reproduce las comparaciones con enteros y fracciones, contrasta 234 cotas con programación dinámica y prueba las identidades de ventanas en 12282 giros de 1131 ciclos racionales primitivos de períodos 2 a 13. Para z/d racional positivo con d impar, en 2565 pasos el numerador siguiente supera 2z. En ese ensayo se mide z+d, que cambia a lo sumo un bit. La prueba de Lean mide directamente x entero positivo. La [salida](evidencia_peso.txt) incluye 148558 ventanas y 82432 tramos.

El [segundo control](control_retorno.py) coteja la condición de entrada al tramo final en 54880 combinaciones de saldo, peso y ancho. Contrasta 390 cotas por parejas con un cálculo de máximo por pesos consecutivos sin redondear. La [salida](evidencia_retorno.txt) conserva los intervalos candidatos y sus máximos. Estos controles finitos no presuponen la existencia de ciclos enteros no triviales.

Antes de añadir el peso exacto de llegada, con Lean 4.32.2 y Mathlib ya preparada, la ejecución limpia del [script común](comprobar_giros.sh) duró 198,44 s. GNU time registró 5103008 KiB de máximo residente. Se compilaron cuatro módulos de base y 49 de esta carpeta en un directorio temporal vacío. Se reprodujeron los seis controles de Python y las [170 consultas de axiomas](axiomas_giros.txt), 155 de Camaleonas, sin `sorryAx`. Para `noventa_cuatro` aparecen `propext`, `Classical.choice` y `Quot.sound`. Las dos premisas externas son argumentos explícitos del teorema.
