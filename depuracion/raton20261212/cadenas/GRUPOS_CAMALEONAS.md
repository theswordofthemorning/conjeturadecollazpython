# Camaleonas · Grupos de tramos y ventanas que cambian de peso

[Camaleonas](../CAMALEONAS.md) · [Cotas explícitas](CADENAS_CAMALEONAS.md) · [Giros de ciclos](ORDEN_EXACTO_CAMALEONAS.md) · [Reproducción](comprobar_moviles.sh)

**Para un origen positivo fijo, el mínimo de tramos necesario para cubrir j entradas crece más deprisa que cualquier múltiplo de log j.** Se permite cortar en cualquier instante, incluso antes de la primera discrepancia. También se puede escoger una fase distinta en cada tramo. La cota es uniforme sobre las elecciones y permite que su número crezca con j.

Se usa el atajo T(x)=x/2 en los pares y (3x+1)/2 en los impares, con x entero positivo. Se cuentan las paridades de las entradas de índices 0,…,j−1, también después de llegar a 1. Las [quince fases](CADENAS_CAMALEONAS.md#qué-se-cuenta) recorren los ciclos de −1, −5 y −17. No hay sorteo ni hipótesis de independencia. Las longitudes se miden en pasos del atajo y b en bits, con x<2^b.

## Por qué se puede dejar crecer el número de tramos

Para cada entero R≥1 fijamos una constante entera K≥1 que satisfaga [Estimacion R (8R) K](../CadenaDeCortes.lean). Se obtiene del [teorema 2 de Evertse, p. 228, (14)](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=5), con S formado por infinito, 2 y 3, T formado por 2 y exponente 1/(8R). El [paso a enteros](../PRECIO_DE_LAS_IMITACIONES.md#el-único-insumo-diofántico) es escrito. Lean recibe la estimación como premisa. Usaremos k₀=⌊log₂ K⌋+1.

Si m tramos cubren j entradas y m≤Rk, [copias](GruposCopia.lean) da

    j+B ≤ 3^k B,                 B=b+k₀+8R.                       (1)

En efecto, agrupar de R en R, con el último grupo posiblemente más corto. En cada grupo el [producto de los cambios](../PrecioFantasma.lean) es como máximo 2^(b+8R). Basta x+136≤256·2^b en el primer factor y 135≤256 en los demás. La estimación con r=8R da 2^(4Rℓ)≤K^R·2^(8R(b+8R)) para la longitud ℓ del grupo. Resulta ℓ≤k₀+2(b+8R)≤2B. Como T(z)<2z para z>1 y T(1)=2, la salida cabe en b+ℓ bits. Así B aumenta a lo sumo a B+ℓ≤3B. Iterar da (1), también para la palabra vacía.

Tomando k=⌈m/R⌉ resulta m≥R log₃(1+j/B)−R. Para **cada R fijo**, si j/b tiende a infinito, el límite inferior de m/ln(j/b) es al menos R/ln 3. En efecto, 1≤B/b≤1+k₀+8R. Como podemos probar esto para todo R, el cociente tiende a infinito. En particular vale para x fijo y j creciente. El orden de los cuantificadores importa. No tenemos una estimación del crecimiento de K con R. Por ello se conservan los [límites numéricos anteriores](CADENAS_CAMALEONAS.md), que se aplican sin K.

## Dos fases de la misma trayectoria

Escribamos xᵢ=Tⁱ(x). Para d≥1 comparamos xᵢ y xᵢ₊d en 0≤i<N. Sea s el número de discrepancias de paridad y supongamos x_N≠x_{N+d}. Eso impide también toda reunión anterior. Para el mismo R y K, [longitud](GruposMoviles.lean) da

    N+B ≤ 3^(⌊s/R⌋+1) B,        B=b+k₀+R(3+2d(R+1)).             (2)

Para cada R fijo, B≤C_R(b+d). Luego si N/(b+d) tiende a infinito, también s/ln(N/(b+d)) tiende a infinito. Aquí pueden cambiar el origen y el desplazamiento. En particular, para una trayectoria inyectiva y d fijo, s/ln N tiende a infinito. Una órbita periódica con d múltiplo del período muestra por qué hay que conservar la hipótesis sobre la reunión.

### El valor exacto en un cambio

Tomamos un grupo de N pasos con s<R. La ventana de d entradas desde i tiene peso pᵢ, su número de impares. Definimos

    Dᵢ = 3^pᵢ−2^d,        Mᵢ = 2^d(xᵢ₊d−xᵢ) = Dᵢ xᵢ + bᵢ.

Cada Dᵢ es impar y no nulo, |Dᵢ|≤3^d y 0≤bᵢ≤3^d−2^d. La última cota se ve componiendo las d aplicaciones afines, pues al añadir el paso de índice u el resto b se convierte en b o en 3b+2^u. Si las dos paridades coinciden, sale de la ventana un bit igual al que entra y Dᵢ₊₁=Dᵢ.

Sea E el producto de D₀ y de los Dᵢ₊₁ que siguen a discrepancias. [VentanaMovil](VentanaMovil.lean) obtiene un múltiplo no nulo de todos los Dᵢ, con |E|≤3^(d(s+1)). Escribimos

    Yᵢ = (E/Dᵢ) Mᵢ = E xᵢ + (E/Dᵢ)bᵢ,
    eᵢ = xᵢ mod 2,         cᵢ = 2Yᵢ₊₁−3^eᵢ Yᵢ.

Los Yᵢ son enteros no nulos. Si hay coincidencia, cᵢ=0 por el paso común de las dos fases. Si discrepan, la parte que depende de xᵢ se cancela porque 2xᵢ₊₁−3^eᵢ xᵢ=eᵢ. Los dos restos y ese bit dan [|cᵢ|≤6|E|3^d](ErrorMovil.lean).

**Cada discrepancia tiene valoración exacta.** [ImparMovil](ImparMovil.lean) demuestra que v cᵢ=2^d E u con u,v impares. En efecto, para fᵢ=xᵢ₊d−xᵢ se puede tomar

    v=Dᵢ Dᵢ₊₁,       u=2Dᵢ fᵢ₊₁−3^eᵢ Dᵢ₊₁ fᵢ.

La discrepancia hace impar a fᵢ. Con el producto E anterior obtenemos v₂(cᵢ)=d. El enunciado formal admite cualquier E divisible por los dos denominadores, y la identidad implica v₂(cᵢ)=d+v₂(E) si E≠0.

### Suma sobre las discrepancias

Sea qᵢ el peso de [0,i), Q=q_N. Al desarrollar la recurrencia se obtiene

    2^N Y_N = 3^Q Y₀ + Σ 2^i 3^(Q−qᵢ₊₁) cᵢ,                     (3)

donde sólo se suma en las discrepancias. [CadenaMovil](CadenaMovil.lean) prueba la suma y las divisibilidades en los cortes. Hay s+1≤R términos. El [producto de sus coeficientes](PresupuestoMovil.lean) está acotado por 2^w, con w=b+R(3+2d(R+1)). De nuevo 2^(4RN)≤K^R·2^(8Rw). Esto da N≤k₀+2w<2B. Por tanto, cada prefijo de 2B pasos, si existe, consume al menos R discrepancias. Se retira ese prefijo y se reemplaza B por 3B. La inducción con s<Rk da N+B≤3^k B, de donde (2).

Otra comprobación escrita de (3) permite aplicar la estimación directamente. Ninguna subsuma no vacía de las correcciones se anula porque sus valoraciones i+d son distintas. Si una subsuma que incluye el término inicial se anulara, el complemento no vacío tendría valoración <N+d, mientras que 2^N Y_N es múltiplo no nulo de 2^(N+d). Esto da una contradicción. La prueba formal de (2) reutiliza la reducción general por prefijos, que admite cancelaciones.

Para [dos recorridos independientes](DOBLES_CAMALEONAS.md) hay una cota complementaria N+P≤2P(7/5)^s bajo la estimación de Evertse hasta dimensión tres. Ahí el ancho P depende de los bits de ambos orígenes.

## Qué queda pendiente

El salto desde un número fijo de copias al límite (1) tampoco excluye que m sea, por ejemplo, del orden de (ln j)². En el [criterio de descenso](../TAMANO_CAMALEONAS.md) interviene una proporción lineal. La estimación (2) sí permite distinguir los desplazamientos de orden pequeño en los [ciclos](ORDEN_EXACTO_CAMALEONAS.md). Ninguna de estas consecuencias resuelve la divergencia. Las dos desigualdades finitas son formales bajo la premisa indicada y los pasos de límite son escritos.

## Reproducción

Se comparte la [comprobación](ORDEN_EXACTO_CAMALEONAS.md#reproducción) con los giros. El [control independiente](control_moviles.py) verifica (3), los signos y las valoraciones mediante aritmética entera. La [evidencia](evidencia_moviles.txt) incluye prefijos sin reunión, las primeras reuniones y las subsumas de las ventanas cortas.
