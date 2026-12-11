# Vicuñas. Cuántos candidatos quedan al gastar un paso por dígito binario

Sea S(Y,t,b) el conjunto de enteros de [Y,cY), con c>1 fijo, que sobreviven a los tres criterios de [Tachadores](TACHADORES.md): descenso real hasta t, encuentro libre triangular hasta t cuando existe X, y predecesoras menores de pendiente directa mayor que uno con hasta b impares. No se supone que Collatz sea cierta.

**Cantidad.** Sean α=ln 2/ln 3 y H=−α log₂α−(1−α)log₂(1−α)=0,9499555… Para todo t≤log₂Y+C₀ y cualquier b,

    |S(Y,t,b)| ≍ Y · 2^{−(1−H)t} /(1+t)^{3/2}.

Las dos constantes dependen sólo de c y C₀. A t=⌊log₂Y⌋ esto da orden Yᴴ/(ln Y)^{3/2}, aun admitiendo todos los filtros inversos del inventario sin tope. Esta afirmación cuenta supervivientes de la prueba; llegar a 1 es compatible con sobrevivirla.

**Destino, condicional a Petojević–Tamura y Leen.** Si t=o(ln Y), se conserva en la población superviviente la distribución global del mínimo orbital, en variación total, incluso para b de orden logarítmico. Una condición suficiente cuando b→∞ es

    2ᵗ · 3^{Hb} / [Y (1+b)^{3/2}] → 0.

Para b acotado basta el resultado [sublogarítmico anterior](DESTINOS_TRAS_LA_CRIBA.md). Por ejemplo, con t=o(ln Y) vale para b=⌊γ log₃Y⌋ con cualquier γ<1/H≈1,05268. El argumento de truncación de abajo cubre también presupuestos que oscilan, aplicando las respectivas estimaciones en sus subsucesiones. Para t/ log₂Y→θ con 0<θ<1 damos más abajo una cota para la diferencia de leyes; queda abierta la igualdad a todo θ fijo.

## Palabras de Terras y número de candidatos

Dₜ cuenta las palabras de t paridades con Pⱼ=3ˢʲ/2ʲ≥1 en cada prefijo, D₀=1. Cada palabra corresponde a una clase módulo 2ᵗ. Para identificar su orden de magnitud, sea Aⱼ la suma de binom(j,s) para 3ˢ>2ʲ. La factorización de Sparre Andersen aplicada a la caminata de incrementos bit−α da

    Σ Dₜ zᵗ = exp(Σ Aⱼ zʲ/j),    t Dₜ = Σ_{j=1}^t Aⱼ Dₜ₋ⱼ.

No hay empates en tiempo positivo pues 3ˢ≠2ʲ. Stirling y el cociente de dos términos sucesivos de la cola binomial dan Aⱼ≍2^(Hj)/√j. Al normalizar z por 2ᴴ, los coeficientes del exponente quedan entre dos múltiplos de j⁻³ᐟ². Su exponencial tiene el mismo orden por coeficiente: para aⱼ=j⁻³ᐟ², j≥1, la convolución a*a≤C a se prueba separando j en dos mitades y sumando la serie convergente. El término lineal da el límite inferior y las potencias superiores se suman con el factorial. Así Dₜ≍2^(Ht)/(1+t)^(3/2). El exponente y la cola de primer paso pertenecen a la caminata clásica. Aquí se usan para la criba simultánea en ventanas de enteros. [Bauer, Godrèche y Luck, caminata binomial con una barrera lineal](https://arxiv.org/abs/cond-mat/9905252) · [Aplicación anterior a los coeficientes de Collatz](https://computoergosum.com/en/principia/collatz.html).

Para el límite superior, si desde m≥Y no se desciende en t pasos, el producto corrector de cada prefijo satisface ρⱼ≤exp(t/(3Y))<2 para Y grande. Es la identidad de [Pandas y Colisiones](PANDAS_FUGA.md), que vale también en un prefijo con repeticiones. De xⱼ=mPⱼρⱼ≥m se deduce Pⱼ>1/2. Anteponer dos impares a esa palabra la inyecta en Dₜ₊₂, puesto que (3/2)²>2. Al truncarlas, Dₜ₊₂≤4Dₜ. Cada resto tiene a lo sumo (c−1)Y/2ᵗ+1 representantes. Esto da la cota superior sin ningún supuesto sobre el primer cruce de Terras.

Para el límite inferior elija L≥0 fijo de modo que (c−1)Y≥6·2ᵗ⁻ᴸ, y K fijo con (3/2)ᴷ≥2ᴸ. Desde cada palabra de Dₜ₋ᴸ₋ᴷ añada K impares. Ahora cualquier continuación de L pasos mantiene Pⱼ≥1. De cada clase módulo 2ᵗ⁻ᴸ guarde sus múltiplos de tres. Tienen período 3·2ᵗ⁻ᴸ; en la ventana aparece al menos la mitad de su cantidad esperada por longitud. Estos m no admiten una predecesora expansiva y ninguno pertenece a 9X±1. Como Dₜ≤2ᴸ⁺ᴷDₜ₋ᴸ₋ᴷ, queda la proporción afirmada. Para los finitos t<L+K se usa la palabra de sólo impares y el mismo argumento de divisibilidad. [Verificación con enteros y dos recurrencias de Dₜ](verificar_adelanto.py).

## Recortar las predecesoras sin perder la población observada

Sea nₛ el número de palabras que cruzan por primera vez al grado s en la lectura inversa. La [prueba por rotaciones](LIMITES_PREDECESORAS.md) da nₛ≤binom(j,s)/j con j=⌊s log₂3⌋. Por Stirling,

    nₛ = O(3^{Hs}/(1+s)^{3/2}),
    Σ_{s≤b} nₛ = O(3^{Hb}/(1+b)^{3/2}),    Σ_{s>B} nₛ/3ˢ → 0.

La segunda cota sale sumando la sucesión geométricamente creciente; la tercera usa H<1. Al pasar de un tope B fijo a b>B, cada palabra nueva excluye a lo sumo una clase ternaria del grado correspondiente. Los candidatos que pasan el descenso ocupan a lo sumo 4Dₜ clases binarias. Cada cruce de clases tiene a lo sumo (c−1)Y/(2ᵗ3ˢ)+1 enteros en la ventana. Dividiendo por el límite inferior para |S(Y,t,B)| resulta que la fracción adicional eliminada es a lo sumo

    C(c,C₀) [Σ_{s>B} nₛ/3ˢ + (2ᵗ/Y) Σ_{s≤b} nₛ].

Bajo la condición del enunciado, primero Y→∞ y después B→∞ hacen desaparecer el error. La distancia en variación total entre dos poblaciones uniformes anidadas es la fracción eliminada, y pasar a su mínimo orbital sólo puede reducirla. Para cada B fijo ya se conoce la ley cuando t=o(ln Y). Esto demuestra la extensión a profundidad inversa logarítmica.

## Qué se conserva con profundidad binaria proporcional a log Y

Sea Cᴸ la constante del teorema 2.11 de Leen para el atajo y traslaciones enteras: la fracción de clases binarias que no fusionan y e y+h equilibradamente en k pasos es ≤Cᴸ√((1+ln(1+h))/k) para h≥1. Para h=0 la fusión es inmediata. Sea p la ley global del mínimo de Leen. Si t/log₂Y→θ∈(0,1) y b es fijo o cumple la condición de truncación anterior, entonces

    limsup distancia_TV(ley del mínimo entre S(Y,t,b), p)
       ≤ min(1, Cᴸ√(ln 2 · θ/(1−θ))).

Es una cota en función de la constante externa, sin evaluación numérica de Cᴸ. [Leen, teorema de sincronización uniforme](https://doi.org/10.5281/zenodo.23268751) · [Leen, ley global del mínimo](https://doi.org/10.5281/zenodo.23269488).

Por truncación basta fijar b=B. En este régimen el descenso real se decide enteramente por la palabra para Y grande. En el primer cruce j≤t, xⱼ=Pⱼ(m+Aⱼ) con Aⱼ=Σ_{i<j, impar}1/(3Pᵢ)≤j/3. Además (1−Pⱼ)/Pⱼ≥1/2ʲ. Como t2ᵗ/3<Y para Y grande, hay descenso en el mismo cruce. En una clase de módulo M=2ᵗ3^max(2,B), una coincidencia libre cuya igualdad afín tenga pendientes distintas elimina a lo sumo un entero por par de instantes. Si las pendientes son iguales, decide toda la clase. Se pueden desechar los O(t²) puntos aislados por clase con coste relativo O(t² M/Y)=o(1), incluso tras seleccionar pocas clases completas.

En una clase retenida, después de t pasos la imagen y recorre una progresión aritmética de diferencia impar q=3^{s+max(2,B)}, donde s cuenta los impares del prefijo. Su longitud N es (c−1)Y/M+O(1). Tome h uniforme en 0,…,q−1 independiente. El entero y+h es uniforme en un intervalo contiguo. El principio de ese intervalo es (3ˢ/2ᵗ)Y(1+o(1)), y el cociente de sus extremos tiende a c uniformemente: el aditivo referido al inicio es ≤Σ 2ⁱ≤2ᵗ y el error de redondeo relativo es O(M/Y). El inicio crece uniformemente. La ley del mínimo en esos intervalos tiende a p en variación total, por la densidad de cada mínimo y que p asigna a algún conjunto finito una masa tan próxima a uno como se quiera.

Tome k=⌊log₂(Y/2ᵗ)−2 log₂ ln Y⌋. Los residuos de y módulo 2ᵏ en la progresión tienen multiplicidad relativa a la media a lo sumo 1+2ᵏ/N=1+o(1). El lema de Leen acota el fallo de fusión de y e y+h por (1+o(1))Cᴸ√((1+ln q)/k). Para cualquier R fijo, los t primeros pasos de m y los siguientes k pasos de y e y+h se mantienen por encima de R, pues Y/2ᵗ⁺ᵏ→∞. Si la fusión se produjo y el mínimo de y+h es ≤R, el mínimo de m es el mismo. La cola de p por encima de R tiende a cero al enviar R a infinito. Esta es una comparación en variación total mediante un acoplamiento, uniforme en cada clase con el s indicado.

Finalmente, las clases con s>(α+ε)t para ε>0 pequeño aportan una fracción que tiende a cero en la población seleccionada: la cola Σ binom(t,s) tiene exponente estrictamente menor que H, mientras el límite inferior conserva un múltiplo de YDₜ/2ᵗ. En el resto usamos ln q≤((α+ε)t+O_B(1))ln 3 y k∼(1−θ)log₂Y. Hacer ε↓0 da el resultado puesto que α ln 3=ln 2. El comportamiento exacto a θ fijo y la ley del mínimo en la frontera θ=1 siguen abiertos.

Los [encuentros desde cualquier entero menor](ENCUENTROS_CON_MENORES.md) extienden el conteo a testigos que alcanzan cualquier punto del prefijo. La nota precisa el coste del presupuesto impar de esos testigos.
