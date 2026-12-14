# Camaleonas · 82 diferencias entre mitades

[Camaleonas](../CAMALEONAS.md) · [Giros propios](GIROS_CAMALEONAS.md) · [Teorema en Lean](MediaVuelta.lean) · [Consultas de axiomas](axiomas_giros.txt) · [Cotejo independiente](evidencia_media.txt)

**Las dos mitades de la palabra de paridades de un ciclo entero positivo de período mínimo par que no pasa por 1 tienen al menos 82 posiciones distintas.** La distancia a la palabra rotada media vuelta es por tanto al menos 164. El resultado vale desde cualquier fase. El argumento general para los giros daba 41 al comparar sólo las mitades.

La [comparación de tres tramos](../cadenas/DOBLES_CAMALEONAS.md#de-la-media-vuelta-a-todos-los-giros) aprovecha que una vez orientada la primera discrepancia, la siguiente sólo deja dos expresiones para la diferencia de las salidas. Con Rhin y la estimación de Evertse hasta tres términos se obtiene una mejora asintótica. Su umbral numérico sigue sin calcularse.

## Qué se compara

Usamos el atajo T(x)=x/2 para x par y (3x+1)/2 para x impar. Cada paso cuenta una entrada. Sean xᵢ=T^i(x), yᵢ=xₗ₊ᵢ, con x>0 entero, l≥1, x₂ₗ=x e y₀≠x. Basta esta última desigualdad aunque 2l no sea el período mínimo. Los índices de la vuelta se leen módulo 2l. Escribimos

    dᵢ = #{0≤j<i : xⱼ e yⱼ tienen paridad distinta},
    k = dₗ,    q = número de impares en [0,2l),
    Δ = 2l log 2 − q log 3.

El logaritmo es natural salvo base explícita. No hay muestreo ni ley aleatoria. Cada diferencia vuelve a aparecer l pasos después con el orden invertido. Así, d₂ₗ=2k y k es independiente de la fase. Las dos entradas de una columna aportan 0 o 2 impares si coinciden en paridad, y 1 si discrepan. Luego q≡k módulo 2.

[media_vuelta](MediaVuelta.lean) recibe **Verificacion71** y **l<2^66 o CotaRhin**. Las [premisas externas](GIROS_CAMALEONAS.md#mapa-índices-y-premisas) son la llegada a 1 de todos los positivos menores que 2^71 y la desigualdad homogénea de Rhin. La primera permite poner M=2^71 como piso de la órbita, pues se supone que x nunca llega a 1. Desde el mínimo m≥M se puede invocar directamente `mitad_minima`. Para l<2^66 basta ese piso. Para l≥2^100, [mitad_extensa](FasesOpuestas.lean) da **k≥133** con Rhin solo, es decir 266 al comparar la vuelta completa. Esta última cota requiere l≥2^100, o período 2l≥2^101.

## Por qué importa el intercambio

El [plazo F(B,s)](PlazoDesacuerdos.lean) es la suma de B₀,…,Bₛ con B₀=B y Bᵢ₊₁=⌈65Bᵢ/41⌉. Si dos valores son menores que 2^B y a los t pasos siguen siendo distintos con a lo sumo s diferencias, t<F(B,s). En particular las dos fases siguen distintas al intercambiarse. En lo sucesivo se gira hasta x=m.

1. **Longitudes grandes.** Con Rhin, m≤(2l)^15. Si l≥2^L y d=⌊log₂ l⌋, entonces m<2^(15(d+2)). La [razón general](RotacionesCamaleonas.lean) da y₀+1≤3^k(m+1). Si k≤81, se tiene 3^k<2^129. El plazo daría l<F(15(d+2)+129,81). Para d=66 ese plazo es menor que 2^66, y al subir d en uno crece a lo sumo al doble por [plazo_escalas](PlazoGiros.lean). Esto excluye l≥2^66. El mismo razonamiento con L=100, k≤132 y 3^132<2^210 usa F(1740,132)<2^100.
2. **Razón entre opuestos.** Supongamos k≤81 y l<2^66. En una mitad que va de u a v, con a impares, la [identidad de producto](ProductoVuelta.lean) da log v−log u=a log 3−l log 2+Eᵤ. El error Eᵤ suma log(1+1/(3z)) en las entradas impares z de esa mitad. Por tanto 0≤Eᵤ≤l/(3M)<1. En la mitad de regreso hay b impares. Al restar las dos identidades desaparece l log 2 y queda

        2 log(v/u) = (a−b) log 3 + Eᵤ−Eᵥ ≤ 81 log 3 + 1 < 130 log 2.

   Aquí |a−b|≤k. [razones_opuestas](FasesOpuestas.lean) aplica la desigualdad en ambos sentidos y desde cada posición. Si una entrada es menor que 2^130, las dos son menores que 2^195.
3. **Acotar m.** En la vuelta completa 0<Δ y 3mΔ≤2l. Las dos primeras [bandas](BandasMitad.lean) dan Δ≥2/10^21 para l<2^66, por lo que m<2^135. Ambos valores iniciales caben en 200 bits y l<F(200,81)<10^19. Entonces Δ≥5/10^20 y m<2^130. La posición 0 queda disponible para iniciar los intervalos del conteo.

## Una fracción que hay que excluir

Cada fila de [la tabla de vecinos](control_media.py) tiene ad−bc=1, Δ(a,b)>0 y Δ(c,d)≤0, donde Δ(u,v)=2u log 2−v log 3. Si Δ(l,q)>0, los coeficientes enteros I=dl−cq y J=aq−bl cumplen I≥1 y (l,q)=I(a,b)+J(c,d). Para l<a+c resulta J≤0 y por tanto Δ(l,q)≥Δ(a,b).

En la fila que da 17/10^20, el límite 10^19 supera a+c pero está por debajo de 2a+c y a+2c. Si J≥1 sólo queda I=J=1. Eso exigiría

    l = 7354673373747273033,    q = 9280564518593852912.

El segundo número es par. Si k≤80, l<F(195,80)=5436870869188877441. Si k=81, q es impar. Esto excluye el par en ambos casos. El control racional comprueba además que en ese par la brecha sí es menor que 17/10^20. Omitir la excepción invalidaría la estimación.

## Cuánto pueden sumar las dos mitades

Sea baja una columna i de [0,l) si xᵢ o yᵢ es menor que 2^130. Para i baja e i≤j≤l, vale j−i<F(195,dⱼ−dᵢ). Las fases siguen siendo distintas al llegar a j. Si dos columnas bajas tienen el mismo dᵢ, distan menos de 195 pasos.

Los [intervalos de la media vuelta](TramosMitad.lean) permiten reutilizar marcas. Se toma p de la tabla y se marca i por dᵢ si dᵢ≤80−p, o por dᵢ−p en otro caso. Con p=0 se conservan todos los valores. Para p>0, las dos desigualdades verificadas en el extremo inferior de cada rango son

    F(195,p) + F(195,40) < l,
    F(195,p) + 2F(195,80−p) < l.

La primera obliga a dᵢ≤80−p o dᵢ>p en cada columna baja. De lo contrario los tramos a ambos lados de i tendrían a lo sumo p desacuerdos cada uno y uno de ellos a lo sumo 40. La segunda impide que dos columnas bajas de extremos distintos compartan marca. En ese caso los tres tramos tendrían a lo sumo 80−p, p y 80−p desacuerdos, respectivamente. Quedan J=82−p marcas por lado, cada una contenida en 195 pasos.

Por el [conteo de tres pasos](SumaCargos.lean), una marca aporta a lo sumo 65·19 por lado en la escala 27M. Las entradas altas aportan a lo sumo 9/2^59 cada una. [SumaMitad](SumaMitad.lean) prueba

    27MΔ ≤ 2J·65·19 + 2l·9/2^59.

La tabla redondea la cota superior hacia arriba usando l<10^19 y la inferior hacia abajo. Los intervalos incluyen el extremo izquierdo y excluyen el derecho.

| l desde | l hasta | p | J | Δ al menos | Superior de 27MΔ | Inferior de 27MΔ |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 418431909043184456 | 0 | 82 | 35/10^19 | 202853 | 223131 |
| 418431909043184456 | 630118245525664765 | 74 | 8 | 19/10^19 | 20073 | 121128 |
| 630118245525664765 | 3992395809636468899 | 75 | 7 | 3/10^19 | 17603 | 19125 |
| 3992395809636468899 | 10^19 | 79 | 3 | 17/10^20 | 7723 | 10837 |

Los cuatro rangos dan contradicción bajo k≤81. Esto acaba la prueba.

## Comprobación y alcance

Desde esta carpeta se reproduce el [control numérico](control_media.py) con

    python3 -B control_media.py --terminos 320 --longitud 16

Tardó 0,77 s con 14560 KiB de máximo residente. Usa fracciones exactas y la serie de logaritmos de [control_giros.py](control_giros.py), independiente de la de Lean. Revisa además todos los conteos acumulados con k≤81 en cada corte. Para las identidades de las fases prueba las 75568 fases de 4955 ciclos racionales positivos primitivos de períodos pares de 2 a 16. Cada palabra se toma una vez por rotación, con el numerador sobre denominador impar común D y el paso impar (3z+D)/2. Sólo 1,2 tiene D=1 en esa muestra. El ejemplo 1,2 tiene k=1 y queda fuera del teorema.

Para la deducción completa, incluidas las [pruebas de los giros](GIROS_CAMALEONAS.md#reproducir-la-prueba), se ejecuta

    sh comprobar_giros.sh

Antes de añadir los tercios, con Lean 4.32.2 y Mathlib ya preparada, [el script](comprobar_giros.sh) tardó 57,43 s con 2682028 KiB de máximo residente por proceso. Se compilaron desde fuentes los cuatro módulos de base y los 17 de esta carpeta en un directorio temporal vacío. Las 75 consultas de axiomas, 60 de ellas locales a esta carpeta, salieron sin `sorryAx`. La comprobación no repite la verificación de Bařina ni demuestra Rhin.

El intercambio de las fases a los l pasos es esencial. Para los demás giros sigue disponible la cota general de 82 en toda la vuelta. La extensión a [tres fases](TERCIOS_CAMALEONAS.md) aprovecha una pareja para limitar las tres filas y reutiliza el [lema común](Pliegue.lean). Las estimaciones no excluyen ciclos con suficientes desacuerdos ni órbitas divergentes.
