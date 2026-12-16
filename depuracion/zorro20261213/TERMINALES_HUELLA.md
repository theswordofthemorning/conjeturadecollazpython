# Ratón, Leonas, Cigarras y Vicuñas · Los terminales de una huella

16 de diciembre de 2026 · C64, B55 y A54 · [Definición de huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) · [Aplicación a dos relojes](FECHAS_TERMINALES.md) · [Evidencia](evidencia_terminales.txt)

## Qué se conserva

Usamos T(a)=a/2 en pares positivos y (3a+1)/2 en impares positivos, continuando después de 1. Para a+1=2ʳv, v impar, ponemos F(a)=3ʳv. Un terminal es un entero positivo que no admite ninguna de las bajadas P, D, R, V. Son exactamente

- 1,
- los valores a≡3 o 7 módulo 12 con F(a)≡3 módulo 4.

Sea S(a) el conjunto de terminales alcanzables desde a por cero o más bajadas. Es finito y no vacío por descenso estricto. Puede tener varios elementos. Por ejemplo, S(41)={27,31}. Para todo plazo entero H≥0 escribimos S(H,x) para la unión de S(Tⁱ(x)) en 0≤i≤H.

**Dos huellas de orígenes positivos x,y con plazos independientes H,J se cortan si y sólo si S(H,x) y S(J,y) tienen un elemento común.** [TerminalesHuella.clase y equivalencia](TerminalesHuella.lean) prueban ambos resultados. Se conserva la respuesta para cada par de relojes y por tanto cada fecha de primer cruce. La pertenencia individual de un m prescrito a una huella es una pregunta diferente, como muestra el [coste del 88](FAMILIA_OCHO.md).

Para la ida, sea b un punto de cruce. Antes de la salida final de cada huella hay un punto a o c alcanzado por bajadas. Si uno es b, se puede deshacer la salida del otro por R o V desde b. Dos salidas del mismo tipo son inyectivas. En la única mezcla restante se tiene

    b=(3a+1)/2=2c+1,    F(c)≡3 módulo 4.

Así 3(a+1)=4(c+1) y F(a)=3F(c). Desde a se permite V y desde c se permite R. Ambas llegan a ⌊a/2⌋. En todos los casos se continúa desde el punto común hasta un terminal. La vuelta usa la salida identidad.

## Cuándo un paso aporta algo

Decimos que hay novedad G(a) cuando S(T(a)) contiene algún terminal ajeno a S(a). Si el primer cruce al aumentar ambos relojes de H a H+1 se produce en H+1, hay novedad en Tᴴ(x) o en Tᴴ(y). Se da la misma condición en el único lado que cambia al ampliar sólo su reloj.

Definimos una regla binaria M(a) en enteros positivos.

1. Aceptar a≡11 módulo 16 o a≡23 módulo 32.
2. Si a=16k+3, sustituirlo por 6k+1 y repetir.
3. Rechazar en los demás casos.

**G(a) implica M(a) para todo a.** En particular son necesarios los residuos 11, 19, 23 o 27 módulo 32. [FechasTerminales.necesaria, ocho y primera](FechasTerminales.lean) prueban el paso recursivo necesario, los ocho residuos equivalentes módulo 64 y la condición de primer cruce. La iteración termina porque 6k+1<16k+3. La regla puede usarse para omitir fechas sin necesidad de la recíproca.

Para el cálculo directo, si a es par se rechaza. En los impares ponemos j=⌊(ν₂(5a+1)−1)/3⌋. Tras j sustituciones el valor b cumple 5b+1=3ʲ(5a+1)/8ʲ. En efecto, la sustitución procede exactamente cuando 16∣5a+1. Basta comprobar b módulo 32.

## Descomposición de las ramas

Las siguientes identidades justifican también la estimación de la frecuencia. Para a impar, T(a) admite R hacia a y F(T(a))=F(a). El paso par no añade nada. Tampoco se añade nada desde a≡1 módulo 4, porque T(a) es par y su otra bajada P ya se obtiene por D desde a, con a=1 directo.

Si a≡3 módulo 4 y F(a)≡1 módulo 4, se tiene S(a)=S(⌊a/2⌋). En efecto V está permitida. La única rama adicional posible es R hacia c=(2a−1)/3. También c≡3 módulo 4, con F(c)=F(a). Por inducción S(c)=S(⌊c/2⌋) y desde ⌊a/2⌋ se llega allí por R.

- Para a≡23 módulo 32, tanto a como T(a) admiten la identidad anterior. Así G(a) equivale a G(⌊a/2⌋), cuya entrada vale 11 módulo 16.
- Para a≡11 módulo 16, F(a)≡3 módulo 4. El único camino posible desde a repite R mientras se pueda, hasta un único terminal s. Desde T(a) se admite además D hacia W=(9a+5)/8.
- Para a=16k+3, sea v=8k+1 y u=6k+1. Se tiene S(a)=S(v) y S(T(a))=S(a)∪S(T(u)) por [FechasTerminales.tercera](FechasTerminales.lean). Se obtiene D desde T(a) hasta 18k+4, que sólo baja a 9k+2=T(u). La rama V pasa por 12k+2 y sólo aporta valores ya presentes por v y u. Desde v se llega a u por D, salvo v=u=1. La única rama adicional posible de v es R, que continúa sólo por R hasta un terminal s, ya que F(v)≡3 módulo 4 y R(v)≡3 módulo 4. Si G(u) vale pero G(a) falla, esa rama existe y W=T(u)=(9v+7)/8 debe llegar a s. Aquí u≡3 módulo 4, luego k es impar y v≡9 módulo 16.

## Densidad sin premisa externa

**Entre los enteros 1≤a≤X, la cantidad con G(a) es 3X/28+O(X^(2/3)).** Es una cuenta uniforme de entradas, sin condicionar por trayectorias ni por ser pendiente. La prueba de esta sección es escrita.

Para M, las dos clases de aceptación inmediata tienen densidad conjunta 3/32. Cada una da exactamente una clase después de j sustituciones, de módulo 16·8ʲ o 32·8ʲ respectivamente. Esto se obtiene al despejar 3ʲ(5a+1)=8ʲ(5b+1) con 3 y 5 invertibles módulo potencias de dos. Las clases son disjuntas y todas las sustituciones intermedias son obligatorias. Hay O(log X) niveles hasta X, con error de redondeo a lo sumo uno por clase. La serie geométrica da 3/28.

Para perder una novedad en alguna de las dos ramas no recursivas del argumento anterior, debe existir un v de uno de estos dos tipos.

| v | p=ν₃(v+1) | W | Terminal exigido |
|---|---:|---|---|
| 11 módulo 16 | p≥0 | (9v+5)/8 | s+1=(2/3)ᵖ(v+1) |
| 9 módulo 16 | p≥1 | (9v+7)/8 | s+1=(2/3)ᵖ(v+1) |

En ambos casos W debe bajar a s. La fórmula de s resulta de repetir R p veces. Poniendo λ=(9/8)(3/2)ᵖ se tiene W+1=λ(s+1)+δ con δ=1/2 o 3/4. Además s≥3 y s+1≥2^(p+1). Para una cadena de n bajadas sea α el producto de sus factores inversos 2, 4/3 y 3/2. Por [la cota de las bajadas](VentanasHuella.lean),

    α(s−1) ≤ W−1,    W+1 ≤ α(s+1).
    1 < α/λ ≤ 1+(2λ+δ−2)/(λ(s−1)) < 1+2/(s−1) ≤ 2.

En particular (4/3)ⁿ≤α<2λ. Como (4/3)³ supera tanto 9/4 como (3/2)², se tiene n<3+3p/2. Escribimos α/λ=2ᴬ/3ᴮ con exponentes enteros. Se tiene A≤2n+p+3≤4p+9 y B≤n+p+2≤5+5p/2. También A≥1. En cada paso inverso el aumento de ν₂(z+1) es a lo sumo el exponente de 2 del factor, como se ve en la [tabla de inversión](FAMILIA_OCHO.md#desplazar-una-cadena-de-bajadas). Por tanto el exponente binario de α es al menos −ν₂(s+1)≥−p−2. Resulta B>0 por la desigualdad estricta anterior.

La separación entera elemental da 1/3ᴮ≤α/λ−1. Por tanto s−1<2·3ᴮ y

    v+1=(3/2)ᵖ(s+1) ≤ 488·3^(3p),

usando √3≤2. Para cada p, v+1 es múltiplo de 3ᵖ. Hasta X hay como máximo min((X+1)/3ᵖ,488·3^(2p)) posibilidades. La suma, partida en 3ᵖ≈X^(1/3), es O(X^(2/3)). Las entradas de tipo 23 módulo 32 sólo duplican y suman uno a una entrada de tipo 11 módulo 16. Para propagar las excepciones por j sustituciones basta contar las entradas menores que (3/8)ʲX en el paso j, pues la sustitución es inyectiva. La suma de esos errores sigue siendo O(X^(2/3)). Esto prueba la densidad, incluso sin excluir todas las coincidencias.

## Hasta dónde vale la recíproca

La comprobación externa incluida en [control_terminales.py](control_terminales.py) da para 0≤p≤4 la restricción s≤38. Para 5≤p≤383 excluye α/λ en el intervalo anterior. Se confrontan los enteros 1≤A≤4p+9 con la mayor potencia de tres inferior a 2ᴬ, y en el otro sentido cada potencia de tres con la siguiente potencia de dos. Para p≤4 basta v≤200. Los únicos casos (v,p,s,W) pendientes de esa cota son (11,1,7,13), (27,0,27,31), (41,1,27,47) y (107,3,31,121). En ninguno llega W a s. Se comprueban tanto las bajadas como la huella literal.

Para 384≤p≤2^65532 se tiene A≤4p+9≤2^65536. La [separación finita ya verificada](RETORNO_ESTRECHO.md#separación-de-potencias) da α/λ−1≥log(α/λ)>1/(2²⁶A), incompatible con 2/(s−1)≤1/(2ᵖ−1). Así, **G y M coinciden para 1≤a<3^(2^65532)** por prueba escrita y controles finitos. Los v inspeccionados son a o menores que a y la recursión sólo disminuye los valores.

La extensión a todos los positivos sigue asimismo de la [premisa entera RhinDesde 2](CALENDARIO_UNO.md#la-premisa-de-rhin-y-su-alcance). En ese caso α/λ−1≥1/A¹⁴ y (4p+9)¹⁴<2ᵖ−1 desde p=384, por comparación inicial y del cociente de términos sucesivos. Esta última extensión mantiene explícita la premisa. Lean no certifica aquí la separación externa, la recíproca ni la densidad. La necesidad formal es suficiente para el [recuento de plazos](FECHAS_TERMINALES.md).
