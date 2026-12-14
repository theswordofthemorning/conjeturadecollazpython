# Camaleonas · 238 diferencias al girar un tercio

[Camaleonas](../CAMALEONAS.md) · [Giros propios](GIROS_CAMALEONAS.md) · [Media vuelta](MEDIA_CAMALEONAS.md) · [Teorema en Lean](GiroTercio.lean) · [Consultas](axiomas_giros.txt)

**Si el período mínimo de un ciclo de enteros positivos que no pasa por 1 es múltiplo de tres, la palabra de paridades difiere en al menos 238 posiciones de su rotación de un tercio.** La misma cota vale para el giro inverso, de dos tercios. Con la palabra escrita en tres filas iguales, al menos 119 columnas contienen ambas paridades.

## Qué significan los tres bloques

Sea T el atajo, x/2 en pares y (3x+1)/2 en impares. Un paso es una entrada. Para l≥1 entero y x>0 entero supongamos T^(3l)(x)=x, T^l(x)≠x y que x nunca llega a 1. Basta esta condición sobre el desplazamiento aunque 3l no sea el período mínimo. Sean y=T^l(x), z=T^l(y). Las fases x,y,z son distintas y T^l(z)=x. A cualquier tiempo i escribimos xᵢ=T^i(x), yᵢ=T^i(y), zᵢ=T^i(z). Las tres filas A,B,C dan las paridades respectivas para 0≤i<l. Trabajamos de forma determinista.

Las [hipótesis externas](GIROS_CAMALEONAS.md#mapa-índices-y-premisas) de [giro_tercio](GiroTercio.lean) son Verificacion71 y la disyunción l<2^64 o CotaRhin. La primera garantiza un mínimo m≥M=2^71. Con m≥M explícito y l<2^64, [tercio_minimo](GiroTercio.lean) no requiere ninguna de las dos premisas. La verificación de Bařina y el teorema de Rhin se usan del mismo modo que en los giros anteriores.

Sean d₁,d₂,d₃ las distancias de Hamming de A con B, B con C y C con A. El [giro de un tercio](TresFases.lean) tiene distancia

    s = d₁+d₂+d₃.

Esto también vale desde cualquier fase y para el giro inverso. Cada columna aporta cero si las tres paridades coinciden, o dos en otro caso. La interpretación por columnas se deduce por inspección de las ocho posibilidades. Lean prueba la suma de distancias y la paridad de s. Puede haber dos filas de idénticas paridades aunque sus valores sean distintos.

## Si hubiera menos de 238 diferencias

En tal caso s≤236 por paridad. Desde x=m elegimos una de las tres parejas con distancia k≤⌊236/3⌋=78. Podría ser la pareja que no contiene el mínimo. Denotamos por F(B,k) el [plazo de comparación](PlazoDesacuerdos.lean), suma de B₀,…,Bₖ con B₀=B y Bᵢ₊₁=⌈65Bᵢ/41⌉. Si las tres fases iniciales son menores que 2^B, entonces l<F(B,k), pues los dos valores de la pareja aún son distintos a los l pasos.

**Acotar la longitud.** Si l≥2^64, por Rhin m≤(3l)^15. La [razón general](RotacionesCamaleonas.lean) respecto al mínimo se aplica a y y a z, pues ambos giros tienen distancia s. Por tanto y+1 y z+1 son a lo sumo 3^118(m+1). Como 3^118<2^188, para d=⌊log₂ l⌋ serviría B=15(d+3)+188. Pero F(1193,78)<2^64 y el plazo crece a lo sumo al doble al aumentar d en uno. Así se obtiene l<2^64.

**Acotar el mínimo.** Para q impares en la vuelta, escribimos Δ=3l log 2−q log 3 con logaritmos naturales. La [identidad del producto](ProductoVuelta.lean) da Δ>0 y 3mΔ≤3l. Por [bandas_tercios](BandasTercios.lean), Δ≥25/10^21 en este rango. Resulta m<2^130.

## Cómo se aprovecha la tercera fila

Desde cualquier fase, sean a,b,c los pesos de A,B,C en impares. Las identidades de recorrido desde x, y, z tienen errores Eₓ,Eᵧ,E𝓏 entre 0 y l/(3M)<1/2, correspondientes a las sumas de log(1+1/(3u)) sobre los impares u. Al eliminar el término común de longitud l resulta

    3 log(y/x) = (2a−b−c) log 3 + 2Eₓ−Eᵧ−E𝓏,
    3 log(z/x) = (a+b−2c) log 3 + Eₓ+Eᵧ−2E𝓏.

Cada diferencia de pesos está acotada por la distancia de las filas. Luego 2a−b−c≤d₁+d₃=s−d₂ y a+b−2c≤d₃+d₂=s−d₁. Aquí aparece el beneficio de que también la tercera pareja necesite desacuerdos.

- Con s≤236 se tiene 236 log 3+1<3·128 log 2. Las [razones de los tercios](RazonTercios.lean) permiten partir de cualquiera de las tres fases. En una columna que contenga algún valor menor que 2^130, los tres valores son menores que 2^258.
- Si l≥630118245525664765, cada pareja debe tener al menos 75 desacuerdos desde la columna del mínimo. De lo contrario l<F(258,74)=452437757910569080. Ahora (236−75) log 3+1<3·86 log 2. Al partir del mínimo los tres valores quedan por debajo de 2^216. Por tanto l<F(216,78)=2392850026256556350.

En ambos casos l<2451557791249091011. Este último umbral es el denominador donde cambia la aproximación unilateral que conviene usar.

## Contar desde una sola pareja

Fijamos las dos filas de distancia k≤78 elegidas desde el mínimo. Una columna es baja si alguna de sus tres entradas es menor que 2^130. Sea eᵢ la distancia acumulada de la pareja fija antes de i. Para i baja e i≤j≤l,

    j−i < F(258,eⱼ−eᵢ).

La cota vale también cuando el valor pequeño es el de la tercera fila. La columna cero es baja. Usamos el [lema común para las marcas](Pliegue.lean), con p según la tabla. La marca es eᵢ si eᵢ≤77−p, y eᵢ−p en otro caso. Para p>0 se verifican en cada extremo inferior

    F(258,p)+F(258,39) < l,
    F(258,p)+2F(258,77−p) < l.

Como en la [media vuelta](MEDIA_CAMALEONAS.md#cuánto-pueden-sumar-las-dos-mitades), la primera cota descarta los conteos centrales y la segunda evita colisiones al reutilizar marcas. Cada marca está contenida en 258 posiciones y hay J=79−p marcas. Cada una puede aportar a lo sumo 86·19 por fila por el [lema de tres pasos](SumaCargos.lean). Al sumar las tres filas se tiene por [SumaTercios](SumaTercios.lean)

    27MΔ ≤ 3J·86·19 + 3l·9/2^59.

Para obtener cotas inferiores de Δ se usa el [lema de vecinos](BandasMitad.lean) con multiplicador tres. En cada intervalo [desde,hasta) la tabla compara el techo de la cota superior, usando para l el tope común, y el piso de la cota inferior.

| l desde | l hasta | p | J | Δ al menos | Superior de 27MΔ | Inferior de 27MΔ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 68915190853568049 | 0 | 79 | 170/10^19 | 387373 | 1083783 |
| 68915190853568049 | 630118245525664765 | 69 | 10 | 17/10^19 | 49135 | 108378 |
| 630118245525664765 | 2451557791249091011 | 74 | 5 | 45/10^20 | 24625 | 28688 |

Los tres intervalos dan contradicción. En consecuencia s≥238. No se concluye que cada pareja tenga 238 desacuerdos.

## Verificación y límites

El [control](control_tercios.py) y su [salida](evidencia_tercios.txt) se reproducen con

    python3 -B control_tercios.py --terminos 320 --longitud 15

Se usaron enteros y cotas racionales de logaritmos. Se comprobaron además las identidades de pesos, distancias y plazos en 31464 fases de 2173 ciclos racionales positivos primitivos, uno por clase de rotación de períodos 3, 6, 9, 12 y 15. La dinámica de numeradores usa un denominador común D impar y el paso impar (3u+D)/2. Ningún ciclo de la muestra tiene denominador uno. Hay 3009 fases con dos filas idénticas en paridad. El control tardó 0,53 s y usó 14516 KiB de máximo residente.

La repetición completa usa [el script común](comprobar_giros.sh) y las [dependencias de la nota de giros](GIROS_CAMALEONAS.md#reproducir-la-prueba).

    sh comprobar_giros.sh

Antes de añadir el orden general, con Lean 4.32.2 y la copia preparada de Mathlib tardó 74,63 s en esta máquina. GNU time registró 2681896 KiB de máximo residente por proceso. Se compilaron los cuatro módulos de base y los 23 de esta carpeta en un directorio temporal vacío. Las 91 consultas de axiomas, 76 de esta carpeta, pasaron sin `sorryAx` y se reprodujeron los tres controles de Python. La consulta de axiomas certifica la deducción con sus premisas. No repite el cálculo de Bařina ni prueba Rhin.

Para cuatro o más filas ya no basta con que una pareja tenga pocos desacuerdos. La [extensión a cualquier orden](ORDEN_CAMALEONAS.md) acota las razones entre fases alejadas del mínimo y permite saltar varias filas. Queda abierta la exclusión de ciclos con suficientes diferencias y la de órbitas divergentes.
