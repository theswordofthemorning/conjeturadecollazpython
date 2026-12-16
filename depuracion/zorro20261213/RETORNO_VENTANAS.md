# Ratón, Leonas, Cigarras y Vicuñas · Dos ventanas para decidir el apoyo

16 de diciembre de 2026 · C59, B50 y A49 · [Mínimos de prefijo](VENTANAS_HUELLA.md) · [Aplicación a 129 bits](PLAZOS_RETORNO.md) · [Evidencia](evidencia_retorno.txt)

## Qué se decide

Trabajamos sobre enteros positivos con T(n)=n/2 en pares y (3n+1)/2 en impares. Se continúa después de 1. Los índices son enteros k≥0, con xₖ=9k+2 e yₖ=81k+20. El objetivo P es la [huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) de uno de esos lados a plazo H o la unión de las dos huellas. Hay apoyo si P intersecta la huella a plazo J de algún xₗ o yₗ con 0≤l<k. H y J son enteros no negativos. Los prefijos incluyen ambos extremos y no se carga al reloj el coste de las bajadas ni del salto final.

**La decisión de apoyo admite un algoritmo polinómico en N=1+⌊log₂(k+1)⌋+H+J.** En el régimen de la fase 3, k≥2²⁰ y H=J=⌊6⌊log₂ k⌋/5⌋, esto da tiempo polinómico en el número de bits del índice. Los plazos libres entran por su valor numérico. La comparación de las dos huellas del propio índice también es polinómica, de modo que se decide la cobertura de la pareja haciendo las consultas por separado.

La prueba de coste es escrita. Lean verifica la reducción aritmética, incluidas las dos cotas que evitan intervalos exponencialmente anchos. Se decide una propiedad de prefijos finitos para un índice dado. Quedan abiertas la frecuencia de las parejas pendientes y la llegada a 1 de todas ellas.

## La ventana del origen

Supongamos que un visitante parte de a y alcanza el mínimo m de su prefijo en el paso j. Sea p el número de impares entre las entradas a los primeros j pasos. Entonces

    3ᵖ a ≤ 2ʲ m
    3·2ʲ m ≤ 3·3ᵖ a + 2ʲ p.

La ventana cerrada para a es por tanto

    (2ʲ/3ᵖ)(m−p/3) ≤ a ≤ (2ʲ/3ᵖ)m.

Para probarlo retrocedemos desde m siguiendo la historia efectiva de paridades. Tras t pasos hacia atrás escribimos el valor como λ(m−δ), con λ=2ᵗ/3ʳ si ya se han invertido r pasos impares. Inicialmente δ=0. La duplicación conserva δ. Al pasar de z a (2z−1)/3 se suma a δ la cantidad 1/(3λ') para el factor nuevo λ'. Como todos los valores son al menos m, se tiene λ'≥1. Así 0≤δ≤p/3 al terminar. [RetornoVentanas.retorno](RetornoVentanas.lean) lo demuestra por inducción con productos enteros.

El mínimo m está entre 1 e Y=81k−61 para k≥1. Ningún prefijo ordinario de los anteriores contiene un múltiplo de 3. Esta restricción afecta al mínimo y a su prefijo. Las bajadas de la huella sí pueden producir múltiplos de 3.

## Dos límites de tamaño

### Valores pequeños del objetivo

Para cada entero positivo a hay dos caminos desde a y desde un extremo izquierdo 9l+2 que alcanzan el mismo punto sin consumir reloj ordinario, y se puede exigir 9l+2≤3a+2.

- Si a no es múltiplo de 3 basta el [corte anterior](HUELLAS_PREFIJO.md#corte-por-un-único-valor), que da incluso 9l+2≤2a+1.
- Si a es par se baja a su mitad y se usa inducción.
- Para a impar divisible por 3 escribimos a+1=2ʳv con v impar y F(a)=3ʳv. Si F(a)≡1 módulo 4 se baja por V a (a−1)/2, que es coprimo con 3, y se aplica el primer caso.
- Si F(a)≡3 módulo 4, el extremo 3a+2=x del índice a/3 tiene F(3a+2)=3F(a)≡1 módulo 4. Su bajada V da (3a+1)/2, que es la salida final I desde a.

Si b∈P, el punto a anterior a su última operación cumple a≤b. Se puede conservar el camino hasta a y sustituir la última operación por el encuentro que acabamos de construir. Por ello **b<3k basta para tener apoyo con J=0**. Si este atajo no se aplica, cada semilla s obtenida al invertir la última operación del visitante satisface 2s+1≥3k. En particular s−1≥k para k≥3. Los casos k=0,1,2 admiten comparación literal.

### Mínimos pequeños del visitante

Si m es coprimo con 3, una de las seis cantidades 2ʳm con 0≤r≤5 es 2 módulo 9. Para m de residuo 1, 2, 4, 5, 7 u 8 se puede tomar r igual a 1, 0, 5, 2, 3 o 4 respectivamente. Desde ese extremo se llega a m con r divisiones por 2. Si quedan al menos cinco pasos para alcanzar m y 32m<9k+2 hay apoyo tan pronto como se haya verificado el sufijo desde m.

En el caso restante, o bien se dispone de menos de cinco pasos, o bien Y<288m. [TamanoRetorno](TamanoRetorno.lean) contiene las dos construcciones y el criterio de decisión con plazos independientes.

## Decisión completa

Para k≥3, después del atajo b<3k, se forman las [semillas](VENTANAS_HUELLA.md#ventanas-para-el-mínimo) S y su mínimo s₀. Se toma L tal que

    4^(L+1) 2ᴶ (s₀−1) > 3^(L+1) 3ᴶ (Y+1).

El mínimo de un prefijo visitante satisface m≥⌈2ᴶ(s₀−1)/3ᴶ⌉−1. Desde esta cota se prueban por separado los m positivos menores que J, para los que la antigua condición de tamaño podía fallar. Para m≥J valen las ventanas del sufijo ya demostradas. Con s∈S, −L≤e≤J+L y −L≤f≤J+2L se toman todos los enteros dentro de

    [(s−1)·2ᶠ/3ᵉ − J, (s+1)·2ᶠ/3ᵉ] ∩ [max(1,J),Y].

Desde cada m coprimo con 3 se itera hasta J sin bajar de m. Se retiene el primer i para el que Tⁱ(m) llega a una semilla mediante bajadas. Si hay varios i, el menor deja el mayor tiempo disponible para el origen. Una interrupción por debajo de m es válida porque se eligió el mínimo en todo el prefijo. También se puede interrumpir si ni el crecimiento máximo permite alcanzar s₀.

Si falla el atajo de cinco pasos, para cada 0≤p≤j≤J−i se prueba la ventana del origen entre m e Y. Sólo se ensayan índices anteriores con a=9l+2 o a=81l+20. La igualdad Tʲ(a)=m da un encuentro real por concatenación con el sufijo retenido. La necesidad se sigue de elegir el mínimo en cualquier encuentro y aplicar las dos ventanas. [TamanoRetorno.exacto](TamanoRetorno.lean) formaliza esta equivalencia. La búsqueda sólo requiere verificar una igualdad para confirmar un origen. Al enumerar todos los testigos se exige además el peso y el mínimo efectivos para evitar registros espurios.

Los [factores óptimos por plazo y residuo](ORIGENES_RESIDUOS.md) refinan el atajo de cinco pasos. Con nueve pasos libres basta 8m<xₖ. Cuando i=0 y sólo quedan bajadas y una salida opcional se puede aplicar la [regla de siete pasos](ORIGENES_HUELLA.md) con la misma cota.

## Coste por índice

Contamos operaciones aritméticas, comparaciones y consultas o inserciones en conjuntos de enteros de O(N) bits. Las potencias de 2 y 3 necesarias se pueden precalcular. Los factores que siguen acotan la versión de decisión con memoria para las bajadas, como en [apoyo_ventanas.py](apoyo_ventanas.py).

1. Todos los prefijos tienen valores de O(N) bits. Las bajadas son estrictas y una cadena de longitud n>0 desde z cumple 3·4ⁿ≤4·3ⁿ(z−1), por [VecinasPrefijo.cota](VecinasPrefijo.lean). Así n=O(N), incluso si la cadena termina en 1.
2. Desde un valor fijo z, cada valor alcanzado por bajadas dista a lo sumo uno de z·2ᵘ3ᵛ, con exponentes enteros de valor absoluto O(N), por [la composición de errores](VentanasHuella.lean). Para cada par de exponentes hay a lo sumo tres enteros. Hay O(N²) valores distintos y un número acotado de operaciones locales por valor. Los saltos finales multiplican el tamaño por una constante. Los dos objetivos y sus semillas reúnen O(N³) valores.
3. El menor L que cumple la cota es O(N). Por semilla se consideran O(N²) intervalos. Si un intervalo intersecta [1,Y], su factor 2ᶠ/3ᵉ es a lo sumo (Y+J)/(s−1)≤81+J/k. Su anchura es por tanto O(N). Resultan O(N⁶) candidatos m, incluidos los menores que J. Ordenar y fusionar los O(N⁵) intervalos no aumenta la cota final.
4. Probar un sufijo desde m requiere O(N) fechas y O(N²) valores distintos de bajada en cada una. Para buscar el origen se prueban O(N²) pares (j,p). Si j<5 la anchura de la banda es a lo sumo 16j/3, incluso usando j en lugar de p. Si quedan cinco pasos o más y se llegó a esta búsqueda, Y<288m. Cuando m≤J basta Y=O(N). Cuando m>J, una banda no vacía exige (2ʲ/3ᵖ)(m−j/3)≤Y y entonces 2ʲ/3ᵖ<432. También aquí la anchura es O(N). Por tanto cada par aporta O(N) candidatos a verificar en O(N) pasos.

Una cota conservadora es **O(N¹⁰)** operaciones en el modelo indicado. Con estructuras deterministas ordenadas se puede añadir un factor logarítmico por consulta. La aritmética exacta de O(N) bits y los conjuntos de tamaño polinómico también dan tiempo polinómico en bits para el plazo adaptativo. La implementación usa enteros de Python y conjuntos, sin promesa de tiempo constante por consulta. La estimación corresponde al algoritmo con eliminación de repeticiones y ambos atajos. Los recorridos de auditoría pueden explorar más ramas.

## Contrastes

[El control de bordes](bordes_retorno.py) compara ambas orientaciones por separado con la unión literal de todos los visitantes menores. Para 0≤k≤64, H en {0,1,5,12} y J en {0,1,3,5,13,21} coincidieron las 3120 consultas, con 2406 apoyos y 714 ausencias. Se examinaron 4291 mínimos candidatos menores que J. El caso k=3665, H=0, J=47 activa el atajo de cinco pasos con m=703 y T⁴²(m)=32987=xₖ. Se contrastan también los seis residuos y los límites por tiempo y por tamaño.

En las [seis fronteras anteriores](VENTANAS_HUELLA.md#resultado-y-alcance) se reutilizaron los 891 mínimos guardados. Las bandas con j dan 13 912 ensayos y con p dan 8387, sin encuentro en las seis filas. Se verificó asimismo el cambio entre los relojes visitantes 48 y 49 en el [caso 885](PLAZOS_RETORNO.md#cuatro-plazos-mínimos) con el objetivo fijo en 25.

La [reproducción conjunta](PLAZOS_RETORNO.md#reproducción) indica los comandos y la [evidencia](evidencia_retorno.txt) conserva versiones, axiomas, resultados y huellas SHA-256.
