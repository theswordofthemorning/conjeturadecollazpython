# Vicuñas. Cuántas palabras superan un umbral de ganancia

Para y Haar en ℤ₃ cuente en M_K(y) todas las palabras inversas legales del atajo cuya ganancia final g=3ˢ/2ʲ es estrictamente mayor que K. Se cuentan palabras, incluso si llegan al mismo entero ternario. La palabra vacía cuenta sólo si K<1. G es el máximo de estas ganancias incluyendo la identidad. Para cada K≥1 el número M_K es finito casi seguramente. Condicionado a G>K, tiene momentos de todos los órdenes q<2 con q>0, uniformemente en K. **El segundo momento es infinito para cada K**, aunque la media condicional tiende a un límite finito cuando K crece.

Escriba μ=(3/4)ln3−ln2 y c=lim K²π(G>K). Se obtiene

    K² E M_K → 1/(2μ),                 E[M_K | G>K] → 1/(2μc).
    c₁ t⁻²/(1+ln t)⁴ ≤ P(M_K>t | G>K) ≤ c₂ t⁻²(1+ln t)⁴     (K≥1, t≥2).

Aquí π y E se refieren a la raíz Haar. El [resultado sobre el máximo](COLA_EXACTA_GANANCIA.md) da 0<c<0,690. La prueba de los momentos emplea dos lemas publicados de Weaver para las palabras que cruzan una barrera. Allí el objeto estudiado es la densidad de Syracuse. Otro antecedente de la renovación para contar caminos es el árbol con posición acotada **en todos los prefijos** de Wren; M_K comprueba la ganancia final y permite caídas intermedias arbitrarias. [Weaver, 146, lemas 1–2 y §§4–6](https://rstation.ai/problems/collatz/papers/146/v1). [Árbol con cota de posición, 308](https://rstation.ai/problems/collatz/papers/308/v1).

## Las dos medias de renovación

Para la palabra w con s impares, su probabilidad de ser legal es 3^(−s). Para α=1 y α=2, los pesos 3^(−s)g^α forman una medida producto en las palabras de cada longitud. Sus respectivos sesgos impares son 1/2 y 3/4. Con x=ln u y Sⱼ=ln g del paseo correspondiente,

    u^α E M_u = Σⱼ≥₀ E_α[exp(α(x−Sⱼ)) 1_{x−Sⱼ<0}].

Sea δ=ln2−(ln3)/2. Las derivas son −δ y μ. Por la [renovación no aritmética](COLA_EXACTA_GANANCIA.md#longitud-del-máximo-y-exceso-sobre-el-umbral), aplicada al paseo reflejado para la deriva negativa, u E M_u→1/δ cuando u↓0 y u² E M_u→1/(2μ) cuando u→∞. La prueba binomial de renovación allí dada admite también el sesgo 1/2 y los incrementos cambiados de signo. La integrabilidad directa del núcleo sale de su cola exponencial unilateral. Para todo u>0, ya E M_u≤u^(−3/2)/(1−β), con β=(1+√3)/(2√2)<1.

Denote por A_v(H) el conteo que además exige ganancia ≤H en todos los prefijos, para H>1 fijo. Al sustraer en la fórmula α=1 las visitas posteriores al primer cruce de H por el paseo justo se obtiene

    lim_{v↓0} v E A_v(H) = P_{1/2}(nunca superar H)/δ > 0.

En efecto, condicionado al primer cruce con ganancia a∈(H,3H/2], la contribución restada es (v/a) E M_(v/a); su límite es uniforme en ese intervalo. Se usa la ley fuerte de Markov en el paseo de palabras, sin imponer independencia entre los hijos de una raíz. La probabilidad de cruzar es ≤1/H por la martingala g bajo bits justos.

## Palabras con máximo de prefijos acotado

Para cada q≥1 finito y 0<v≤1 se tiene

    ||A_v(2)||_q ≤ C_q (1+|ln v|)²/v.

A longitud j y peso s, en una raíz dada, los valores del aditivo real normalizado V están espaciados por al menos uno. En lectura inversa se tiene V=(1/(3g)) Σᵢ g_(tᵢ), sumado sobre los pasos impares tᵢ. Por tanto V≤2j/(3g) en el conjunto con ganancia de prefijos ≤2. El espaciado se deduce del numerador entero distinto a longitud y peso fijos y de la congruencia módulo 3ˢ. Si hay pares al final inverso, se conservan en la longitud fija. [Identidad de clase](CLASE_COMPLETA_DE_FUSION.md#clasificar-una-clase-completa-a-plazo-h).

A fecha j y con g>v, al sumar sobre s los conteos ≤1+2j/(3g) se obtiene ≤C(j+1)/v en cada raíz, porque al aumentar s la ganancia se triplica. La esperanza del conteo a fecha j es a lo sumo v^(−3/2)βʲ. Hasta J=⌈C_q(1+|ln v|)⌉ se suma directamente el extremo por raíz. Después se usa ||Z||_q≤||Z||_∞^(1−1/q)(E Z)^(1/q) y se suma la cola geométrica. Por ejemplo, basta fijar C_q con β^(J/2)≤v y absorber el factor polinómico en la otra mitad de la exponencial. Esto prueba la desigualdad incluso para q>2.

## Transporte al primer cruce de B

Fije B≥1. Las palabras de primer cruce terminan en un impar. Si hay n impares, la ganancia a=3ⁿ/2ᵗ está en (B,3B/2]; a n fijo sólo hay una fecha t posible. Cada palabra ocupa un cilindro de masa 3^(−n). La medida inclinada de esa palabra es a²3^(−n), y la suma en todas las palabras de primer cruce es uno. Detrás del prefijo legal el cambio afín deja Haar fresca. Sea Sₙᴮ la unión de los cilindros de primer cruce con n impares.

Si a cada palabra de primer cruce w se le asigna una función no negativa de su raíz hija con norma q a lo sumo L, la suma Z de todas estas funciones sobre los prefijos legales en la misma raíz satisface, para todo 1≤q<∞,

    E Z^q ≤ C_q L^q / B².

Para q=1 se suma cada prefijo. Para q>1 agrupe por n. En una fibra con m palabras, Minkowski acota la integral condicional de la suma elevada a q por m^q L^q. Por espaciado de los aditivos, m^q≤C_q Σ_w(1+V_w^(q−1)) dentro de esa fibra. Si E es unión de cilindros de orden n, la contribución de Zₙ sobre E queda por tanto acotada por C_q L^q B^(−2) E_*[(1+V_τ^(q−1))1_{τ=n, Y_τ∈E}], donde τ cuenta impares hasta el cruce y la ley inclinada tiene separaciones 3/4ᵉ.

Se usan exactamente dos controles externos. El lema 1 de Weaver da sup_B E_* exp(cV_τ)<∞. Su lema 2 acota P_*(τ=n+k,V_τ≤u,Y_τ∈Sₙᴮ) por C u P_*(τ=n)exp(−ck) para k,u≥1. Tome u=k+1, sume en n y controle V_τ>u con el momento exponencial. Cada palabra sólo tiene un n=τ−k. Se obtiene Σₙ ∫_{Sₙᴮ} Zₙ₊ₖ^q ≤C_q L^q B^(−2)exp(−c_q k), incluido k=0 por el primer lema. Finalmente particione por el primer n cuyo soporte contiene la raíz. En esa parte, la potencia de Σₖ≥₀ Zₙ₊ₖ se acota por C Σₖ exp(εk) Zₙ₊ₖ^q, por Hölder con pesos geométricos y 0<ε<c_q. La suma da la desigualdad. Es la partición por primera profundidad de Weaver aplicada a estas funciones de continuación. [Lemas y partición originales](https://rstation.ai/problems/collatz/papers/146/v1).

## Separar según la máxima ganancia de la palabra

Sea Z_{K,B} el número de palabras de ganancia final >K cuyo máximo de prefijos está en (B,2B], con B≥K≥1. Después del primer cruce de B los sufijos pertenecen a A_(K/a)(2B/a). Como 2B/a≤2, las dos estimaciones anteriores dan

    ||Z_{K,B}||_q ≤ C_q B^(−2/q) (B/K)(1+ln(B/K))².

Para 1≤q<2 sume sobre B=K,2K,4K,… por Minkowski. Resulta E M_K^q≤C_q K^(−2). Para 0<q<1 basta M_K^q≤M_K. Para la cola superior, al sumar en norma tres hasta B=KU, U potencia de dos, la serie geométrica da ||Σ Z||₃³≤C K^(−2) U(1+ln U)⁶. Todo lo restante exige G>KU. Por Markov y π(G>KU)≤(KU)^(−2), escoja U comparable a t/(1+ln t)² para t grande. Se obtiene π(M_K>t)≤C K^(−2)t^(−2)(1+ln t)⁴.

Para el extremo contrario cuente sólo las continuaciones A_(K/a)(4/3). Sus palabras quedan en la banda (B,2B]. Si B/K es suficientemente grande, su media en cada hijo es ≥c₀a/K, por la renovación con H=4/3. Los distintos prefijos de primer cruce no pueden producir la misma palabra entera. Obtenemos E Z_{K,B}≥c₁/(KB), sumando las masas 3^(−n) y usando Σ a²3^(−n)=1 y a≤3B/2. La banda sólo ocupa raíces con G>B de medida ≤B^(−2). Por tanto al menos la mitad de esa esperanza viene de Z_{K,B}>c₁B/(2K). Cauchy–Schwarz y el extremo de norma dos dan

    π(Z_{K,B}>c₁ B/(2K)) ≥ c B^(−2)/(1+ln(B/K))⁴.

Elija B/K proporcional a t para el extremo inferior. Al dividir por π(G>K), comparable a K^(−2) uniformemente en K≥1, quedan las cotas condicionales. Las potencias logarítmicas de estas cotas dejan abierto el equivalente puntual de la cola.

Para el segundo momento se puede evitar la pérdida logarítmica. Por Cauchy–Schwarz directamente en el soporte, E Z_{K,B}²≥B²(E Z_{K,B})²≥c/K², uniformemente para B/K grande. Las bandas diádicas cuentan conjuntos disjuntos de palabras, de modo que M_K²≥Σ_B Z_{K,B}². La serie de sus esperanzas diverge. Esta divergencia y la finitud de la media describen el coste de raíces poco frecuentes con muchas ramas.

[Cotejo exacto de bandas, primeros cruces y continuaciones](cotejar_cantidad_ramas.py) · [Evidencia](evidencia_cantidad_ramas.txt).
