# Ratón, Leonas, Cigarras y Vicuñas · Dos continuaciones deciden la salida uniforme

16 de diciembre de 2026 · C56, B47 y A46 · [Primer encuentro en quince](QUINCE_DOBLE.md) · [Alcance de las huellas](CINCUENTA_PESO.md) · [Evidencia](evidencia_peso.txt)

## Qué se decide

Sobre los positivos, T(n)=n/2 para n par y (3n+1)/2 para n impar. Se continúa tras 1. Con k≥2²⁰, sean xₖ=9k+2, yₖ=81k+20, h=⌊log₂ k⌋ y H(k)=⌊6h/5⌋. Un lado tiene **salida por visita o corte** si entre las fechas 0 y H(k) alcanza un extremo xₘ o yₘ con 0≤m<k, o un valor z con 2(z+1)≤xₖ. La visita exige el extremo mismo, con reloj cero para el visitante. Cualquiera de las dos condiciones da [apoyo por huellas](HUELLAS_PREFIJO.md#corte-por-un-único-valor).

Escribir k(a)=30 805+32 768a con a natural. Ambas órbitas se reúnen en 15. Por tanto basta la salida de una para que, suponiendo resueltos los índices menores, ambas lleguen a 1.

Fijar d=15+j. La **garantía uniforme** en k(a) pide una salida por visita o corte en cada k(a)+2ᵈt con t entero positivo, al plazo propio del desplazado. Se exige 15≤d≤399 y al menos una de las condiciones a≥32 o d≥20.

**Basta probar los dos residuos a y a+2ʲ hasta la fecha d+1 mediante la prueba común de abajo.** Si ambos dan señal, todos los desplazados tienen salida. Si falla uno, hay desplazados arbitrariamente grandes sin esa salida. El recíproco se refiere a este criterio concreto. En [una familia infinita](CINCUENTA_PESO.md) las huellas permiten resolver la obligación aun cuando falla el criterio.

## Salida en un mismo índice

Escribir a para el lado de partida en esta sección, e=0 para x y e=2 para y. Sean z=Tⁱ(a), p el número de impares entre las entradas de los primeros i pasos, w=p+e y X=xₖ. Así 3ᵉX<a+1 y a≤3ᵉ(X+1). La señal a fecha i se activa si se cumple alguna fila.

| Operación | Condición de tamaño | Señal de peso | Residuo exigido en ambas pruebas |
|---|---|---|---|
| Corte | 2(z+1)≤X | 2·3ʷ<2ⁱ | Cualquiera |
| Visita a xₘ | z<X | 3ʷ<2ⁱ | z≡2 módulo 9 |
| Visita a yₘ | z<yₖ | 3ʷ<9·2ⁱ | z≡20 módulo 81 |

[**FiltroPeso**](FiltroPeso.lean) prueba que hay salida hasta L si y sólo si hay señal hasta L, para k≥2²⁰ y L≤400. Por ello también coincide la primera fecha en ese intervalo.

1. La necesidad vale para todo i. Se tiene 3ʷX<3ᵖ(a+1)≤2ⁱ(z+1) por la [cota de trayectoria](EntradaDirecta.lean). En la tercera fila el residuo y z<yₖ implican z+1≤9X. Las tres comparaciones se deducen multiplicando y cancelando X.
2. Si falta salida hasta L, cada iterado allí cumple 2(z+1)>X y por tanto z≥1 000 000. La [separación de potencias](SeparacionDoble.lean) y p≤400 dan

       2ⁱ(3 000 000−p)z ≤ 3 000 000·3ᵖa,
       2 999 000·2ⁱ(z+1) ≤ 3 000 000·3ʷX.

   Para la segunda desigualdad se usa 2 999 400(z+1)≤(3 000 000−p)z y 2 999 000(X+1)≤2 999 400X.
3. Si A<B es la comparación de peso de cualquier fila, se cumple 3 000 000A<2 999 000B. De lo contrario, `SeparacionDoble.minimo` daría igualdad de los exponentes en ambos productos. En el corte una señal exige i≥1. En las tres filas w≤402. Aplicando el margen de la segunda desigualdad se obtiene el corte, z<X o z<9X según la fila. Esto contradice la ausencia de salida.

La existencia hasta L es la equivalencia usada. Después de la primera salida puede perderse el suelo empleado en la prueba.

### Un contacto se desplaza

[**SalidaLevantada**](SalidaLevantada.lean) funciona sin límite de pasos. Supóngase que en i los dos lados se reúnen en un extremo del índice m<k y los pesos desde x e y son p y p−2. En k+2ⁱt las imágenes se desplazan en la misma cantidad 9·3ᵖt. Si el extremo era xₘ se obtiene x de índice m+3ᵖt. Si era yₘ se obtiene y de índice m+3ᵖ⁻²t. La comparación de peso de la fila correspondiente obliga a que el incremento del índice de destino sea menor que 2ⁱt para t positivo. También se conserva el orden en t=0.

## La prueba común

Desde aquí a vuelve a ser el parámetro de k(a). Según [ClasePeso](ClasePeso.lean), en la fecha 15 se alcanza

    Z(a) = 499 610 + 531 441a,     Z(a)≡2 módulo 81,     w=10.

Ambas salidas tienen entonces la misma prueba. La única señal anterior posible está en x, a fecha cero, cuando a≡5 módulo 9. La tabla formal usa nueve representantes y las quince fechas de 0 a 14. Sumar 9 al parámetro desplaza ambos inicios por múltiplos de 81·2¹⁵ y conserva esos datos.

Llamemos S(a,j) a la existencia de señal desde 15 hasta 15+j, con ambos extremos incluidos. A cada paso, desde (w,r), donde r es el residuo actual módulo 81, actualizar según la paridad efectiva del valor antes de aplicar T.

| Paridad | Peso siguiente | Residuo siguiente módulo 81 |
|---|---:|---:|
| Par | w | 41r |
| Impar | w+1 | 41(3r+1) |

Como 2·41≡1 módulo 81, ambas actualizaciones son exactas. Para calcular S(a,j) basta a módulo 2ʲ. En efecto, un cambio en a por 2ʲt conserva las primeras j paridades desde Z y los residuos por la divisibilidad de 531 441 por 81. Al sumar precisamente 2ʲ, el valor en el paso j cambia en un múltiplo impar de 531 441. La nueva paridad se invierte. Esto establece por inducción una biyección entre las 2ʲ clases y las palabras de j paridades.

La condición que decide la garantía uniforme es

    S(a,j+1) y S(a+2ʲ,j+1),      d = 15+j.

Un desplazamiento equivale a sustituir a por a+2ʲt. La paridad de t selecciona una de las dos clases. Si ambas dan señal, d+1≤400 permite aplicar la equivalencia. El índice desplazado es al menos 2ᵈ, luego H≥d+1. Con la reunión en 15, una sola salida cubre la pareja. Se usa la señal común porque una señal anterior exclusiva de x depende también de a módulo 9.

## Por qué un fallo produce infinitos índices

Este sentido no necesita el límite 400. Supóngase que al menos una de las dos continuaciones evita la señal común hasta d+1.

1. Se puede elegir una continuación sin señal cuyo valor sea distinto de 1 módulo 3. Si el valor en d es 1 módulo 3, ambos sucesores son 2 módulo 3. Si es distinto de 1, se puede tomar el sucesor impar, entendiendo por ello aplicar la rama impar de T. Esa rama produce un valor 2 módulo 3 y distinto de 2 módulo 9. No hay señal por visita y el cociente 3ʷ/2ⁱ crece por un factor 3/2, de modo que tampoco hay señal por corte.
2. Repetir la elección impar n veces. A cada paso se conserva todo el prefijo anterior. Es la construcción de [ContinuidadPeso](ContinuidadPeso.lean). Se logra un parámetro b=a+2ʲt con 0≤t<2^(1+n), sin señal común hasta 15+J donde J=j+1+n, con al menos n impares desde Z.
3. Dado cualquier límite M, tomar s=35+2j+a+M y n=2s. Poner A=b+c·2ᴶ con c=1 o 2 para evitar A≡5 módulo 9. Se puede elegir porque 3 no divide 2ᴶ. El desplazamiento es positivo, 2ᴶ≤A<4·2ᴶ y M<k(A)<2^(15+J+2). Por tanto H(k(A))≤⌊6(16+J)/5⌋≤3s.
4. En toda fecha posterior hasta H, el peso sigue siendo al menos 10+2s. Se tiene 3^(10+2s)≥9·2^(3s) porque 3²≥2³. Ninguna de las tres señales puede activarse. La elección de c descartó también la visita inicial en x. Por necesidad, ninguno de los dos lados tiene salida por visita o corte.

[UmbralPeso](UmbralPeso.lean) verifica la construcción, la equivalencia y la cobertura por huellas cuando se obtiene la garantía. No se presupone que las paridades posteriores a J sean independientes. Sólo se usa que el peso no disminuye.

## Cuántas clases quedan sin garantía

Para d≥20, j=d−15, tomar una vez cada 0≤a<2ʲ. Sea B(d) la cantidad que admite algún desplazamiento positivo k(a)+2ᵈt sin visita ni corte de los dos lados al plazo propio. No se cuentan los desplazamientos individualmente. Sea α=log₃ 2. Con n=j−4 y s=⌈αn⌉ se tiene, sin límite superior en d,

    binom(n,s)/n ≤ B(d) ≤ Σ binom(j,r),
    donde la suma recorre 0≤r≤j con 4·3^(10+r)>2ᵈ.

**Cota superior.** Para un desplazado sin salida escribir X para su extremo izquierdo, m=⌊X/2ᵈ⌋≥1 y p para su peso en d. La implicación X<2ᵈ(m+1) ⇒ Tᵈ(X)<3ᵖ(m+1) se prueba por inducción separando el primer paso. Si 4·3ᵖ≤2ᵈ entonces

    2(Tᵈ(X)+1) ≤ 2·3ᵖ(m+1) ≤ 4·3ᵖm ≤ 2ᵈm ≤ X.

Sería un corte en d≤H. Ahora p=10+r con r el número de unos de la palabra de j bits. La biyección da la suma.

**Cota inferior.** Fijar cuatro unos iniciales desde Z. Es la clase a≡5 módulo 16 porque Z(a)≡10+a módulo 16. La palabra empieza en los residuos 2, 44, 26, 80, 80 y no da señal. A fecha 19 se cumple 3¹⁴≥9·2¹⁹. Elegir para los n bits restantes una palabra donde cada prefijo de longitud l y peso r cumpla 3ʳ≥2ˡ. Así se mantiene 3ʷ≥9·2ⁱ hasta d. Se puede añadir todavía un paso impar sin señal, luego la construcción anterior da desplazamientos sin salida.

Entre las palabras de n bits con s unos, cada órbita de rotación tiene al menos una palabra de ese tipo. Asignar al bit u el incremento u−α. La suma total es no negativa. Empezando justo después de un mínimo de las sumas parciales, todos los prefijos de la rotación tienen suma no negativa, incluso al cruzar el final. Cada órbita contiene a lo sumo n palabras. Esto demuestra la cota aunque haya palabras periódicas.

**Exponente.** Como α>1/2, en la cota superior basta multiplicar el primer coeficiente binomial de la suma por j+1. En ambos extremos la proporción de unos tiende a α. De la fórmula de Stirling se obtiene

    log₂ B(d) = H₂(α)d + O(log d),
    H₂(u) = −u log₂ u − (1−u) log₂(1−u),
    H₂(α) ≈ 0,94995552718833.

La fracción B(d)/2ʲ tiende a cero. [CotaPeso](CotaPeso.lean) formaliza la barrera de la cota superior y la suficiencia del arranque con margen para dejar una continuación libre. La biyección como recuento, las rotaciones, las cotas binomiales y la asintótica son prueba escrita. El [umbral 0,91](UMBRAL_CONOS.md) se refiere a excepciones a una reunión. Aquí todos los índices ya se reúnen en 15.

## Conteo exacto por paridad

[ramas_peso.py](ramas_peso.py) propaga las masas de las palabras sin señal en cada estado (w,r), empezando con una unidad en (10,2). Se retira cada palabra al dar señal. Un segundo recorrido reconstruye las masas de cada destino s desde el antecedente par 2s y los tres antecedentes impares, estos últimos sólo si s≡2 módulo 3. Son las tres soluciones de 3r≡2s−1 módulo 81. Se comprueban todos los estados en cada nivel, las sumas entre niveles y las dos cotas binomiales. Hasta d=31 se comprueban además las dos continuaciones de cada padre con órbitas efectivas.

| d | Clases | Ya con señal en d | Ambas continuaciones nuevas | B(d) |
|---:|---:|---:|---:|---:|
| 20 | 32 | 19 | 4 | 9 |
| 26 | 2048 | 1947 | 24 | 77 |
| 32 | 131 072 | 128 401 | 44 | 2627 |
| 42 | 134 217 728 | 132 947 567 | 100 337 | 1 169 824 |

La [tabla completa](ramas_peso_20261216.txt) conserva los 380 niveles de d=20 a 399 con enteros arbitrarios. En d=399 la fracción sin garantía es aproximadamente 1,126·10⁻⁹. La [serie agregada](cruce_peso_20261216.jsonl) incluye los niveles hasta d=67 para mantener todos los conteos de esta serie dentro de 2⁵². La fórmula registra señal previa o con el paso par y la copa registra señal previa o con el impar. La intersección es la garantía uniforme. Las denominaciones par e impar aluden a la rama de T en d, que puede intercambiarse al variar el representante.

[Reproducción conjunta de las dos fichas](CINCUENTA_PESO.md#reproducción).
