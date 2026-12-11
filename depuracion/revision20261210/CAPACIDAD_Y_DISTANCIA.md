# Cigarras. La capacidad crece con la distancia, incluso en los peores desplazamientos

Sean x y 3ᵍx+d los sitios iniciales, con pesos 0 y g≥0, y x uniforme en residuos binarios. En tiempo del atajo T, f(g,d) cuenta en esperanza las salidas de la igualdad de pesos antes de la fusión equilibrada. Para g fijo y |d| suficientemente grande se cumple, con constantes positivas,

    c √ln ln |d| ≤ f(g,d) ≤ C √ln |d|.

En particular no hay una sucesión de desplazamientos de módulo creciente con capacidades acotadas. Para pesos iniciales iguales, la escala en promedio de los d de [1,R] es **Θ(√ln R)**. La fracción con f(0,d)≤s está acotada por C(1+s)/√ln R para s≥0 y R≥3. Así, para cada ε>0, al menos 1−ε de los desplazamientos tienen f entre c_ε√ln R y C√ln R cuando R crece. Las estimaciones son de la cadena 2-ádica local; el equivalente de Leen sólo se necesita para leer 2[g+f(g,d)]/√π como el coeficiente exacto de la cola para cada estado fijo.

## Cuántos desplazamientos pueden tener poca capacidad

Escriba S_k(x) para la cuenta de impares de los primeros k pasos. Elija d en cualquier bloque completo de 2ᵏ desplazamientos consecutivos y x independientemente uniforme en residuos. Los residuos de x y x+d módulo 2ᵏ son independientes y uniformes. La biyección entre residuos y palabras de paridad da dos cuentas binomiales independientes y por tanto Z=S_k(x+d)−S_k(x) tiene la ley de Bin(2k,1/2)−k. Su masa puntual máxima es U_k=binom(2k,k)/4ᵏ. Además E|Z|=k U_k: para j>k, (j−k)binom(2k,j)=k[binom(2k−1,j−1)−binom(2k−1,j)], y se telescopa usando simetría.

Para cada d por separado, Eₓ|Z|=EₓM_k≤f(0,d), por la deriva del nivel absoluto. En cada bloque completo la media de f es al menos k U_k∼√(k/π). Si f(0,d)≤s entonces Pₓ(|Z|≤2s)≥1/2 por Markov (para s=0 vale uno). La fracción de esos d en cualquier bloque de longitud 2ᵏ queda por tanto acotada por 2(2⌊2s⌋+1)U_k. Para [1,R] tome k=⌊log₂ R⌋ y cubra por dos bloques completos; para la media inferior basta el primer bloque. La [contracción antes del primer retorno](CAPACIDADES_DE_PARTICIONES.md#ley-e-identidad-de-conservación) da f(g,d)≤31+√n con n=O(1+ln(2+|d|/3ᵍ)), lo que completa la media superior y la cota individual superior.

## Cuando el desplazamiento contiene una gran potencia de dos

Para todo entero impar v, con signo arbitrario, y k suficientemente grande se tiene uniformemente

    f(0,2ᵏv) ≥ c √ln k.

En los primeros k pasos las paridades coinciden, no hay salidas de cero y la distancia se convierte en 3ˢv, con s=S_k(x). A prefijo fijo el sitio futuro tiene pendiente impar en el parámetro libre, de modo que f(0,2ᵏv)=E_s f(0,3ˢv), s binomial justo de k ensayos. Sea ℓ=⌊(log₂k)/2⌋≥3. Las potencias de 3 módulo 2ˡ tienen período P=2^(ℓ−2). Se obtiene de v₂(3ʲ−1)=1 para j impar y 2+v₂(j) para j par. Al multiplicar por v se conserva el período. Para cada clase de s módulo P, la masa binomial es ≤1/P+2 max_j P(s=j): a cada lado de su modo los términos espaciados en P se acotan por los bloques intermedios divididos por P, salvo a lo sumo dos términos máximos. Como P≤√k y el máximo es O(1/√k), la ley de d′=3ˢv módulo 2ˡ está dominada por C₀ veces la uniforme, con C₀ absoluto.

Con un x′ fresco, la probabilidad promediada de |S_ℓ(x′+d′)−S_ℓ(x′)|≤a es por tanto ≤C₀(2⌊a⌋+1)U_ℓ. Tomando a=η√ℓ con η>0 absoluta suficientemente pequeña queda ≤1/2 para ℓ grande. El valor esperado absoluto de esa diferencia aporta una cota inferior a E_s f(0,3ˢv). Esto prueba la afirmación sin ninguna condición sobre el tamaño de la parte impar v.

## Por qué también diverge el mínimo sobre todas las distancias grandes

Elija t=⌊log₃|d|⌋−1. Hasta la fecha t no puede haber fusión equilibrada en ningún prefijo. En efecto, si los pesos coinciden en j y el sitio de peso inicial g ha sumado s impares, la igualdad exige 3ˢd=B₁−B₂, con ambos numeradores aditivos B entre 0 y 3ʲ−2ʲ. Luego |d|≤3ʲ. En lo que sigue, si un nivel cero se alcanza antes de t tendrá distancia distinta de cero.

Fíjense k=⌊√t⌋ y K=⌊√ln t⌋. Deténgase cuando se completen K salidas de nivel cero o se alcance nivel cero con v₂ de la distancia ≥k. En el segundo caso, condicionando al prefijo, quedan al menos c√ln k salidas en esperanza por la sección anterior. En el primero ya se cobraron K. Demostraremos que, con probabilidad 1−o(1), hay una de esas dos paradas antes de t.

Si g>0, se dedica hasta ⌊t/4⌋ a la primera llegada a cero. Por la [cota uniforme del reloj al empate](CIGARRAS_ORDEN_DE_LA_COLA.md#el-reloj-hasta-el-próximo-nivel-cero), la probabilidad de que no baste es O(g/√t). En cada nivel cero sin detener, v₂<k. Ambas paridades comunes reducen la valoración en uno hasta que d queda impar, y entonces se sale en un paso: en total ≤k pasos por salida. Las K esperas cuestan ≤Kk≤t/4 para t grande. Cada excursión positiva siguiente parte de nivel uno y recibe hasta ⌊t/(2K)⌋ pasos. Condicionando al comienzo de cada una, por la misma cota de empate su probabilidad de exceder el plazo es O(√(K/t)). La unión cuesta O(K^(3/2)/√t). Si todos los plazos se respetan, se llega a la parada prometida; la absorción prematura está excluida de modo determinista. Basta pagar estos errores una vez. Por la propiedad de Markov en la parada,

    f(g,d) ≥ min(K,c√ln k) [1−O((g+K^(3/2))/√t)].

De aquí sale la cota individual anunciada, incluso uniformemente para g=o(√ln|d|). El margen entre √ln ln |d| y √ln |d| para los peores desplazamientos sigue abierto. Una medición truncada de f puede quedar muy por debajo de su valor final cuando la distancia es una gran potencia de dos.

## Qué implica para los vecinos ordinarios

La [ley de fronteras](FRONTERAS_DE_EXPONENTES.md) admite también la familia estacionaria x+i, i∈ℤ, con todos los pesos iniciales cero. Ahora la capacidad entre dos índices a distancia r es f(0,r), de modo que f(0,r)/r→0. El conteo de traslaciones de aquella nota demuestra que toda configuración con un número **finito** de fronteras tiene número par, salvo masa cero. Los conjuntos infinitos siguen pudiendo aparecer. Si sólo hubiera configuraciones finitas y el número de sitios del color minoritario, integrado sobre los patrones anclados en su primera frontera, fuese finito, la capacidad f(0,r) estaría acotada uniformemente: un desacuerdo de los extremos exige que algún extremo esté en la minoría y hay a lo sumo dos veces su tamaño en traslaciones. La divergencia demostrada aquí excluye esa combinación. Para los exponentes de la rampa, los pesos iniciales sí varían y los patrones finitos impares llevan una unidad de masa anclada.

En [Lean](CigarrasDistancias.lean) se certifican la suma por traslación en todo grupo abeliano finito, el levantamiento del prefijo común y la frontera entera anterior a una fusión. La estimación de los retornos y las cotas asintóticas tienen prueba escrita.

[Cotejo por dos órbitas, residuos y binomiales](cotejar_capacidad_distancia.py) · [Evidencia](evidencia_capacidad_distancia.txt).
