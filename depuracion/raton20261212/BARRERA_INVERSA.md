# Sitios que exigen un camino largo para llegar desde abajo

[Aplicación a las 96 familias](VENTANA_FAMILIAS.md) · [Control por dos recorridos](barrera_inversa.py) · [Datos exactos](evidencia_barrera_inversa.txt)

Trabajamos con T(x)=x/2 en pares, (3x+1)/2 en impares. El parámetro h es un entero ≥1. Escribimos

    a = ln 2 / ln 3,    H = −a ln a − (1−a) ln(1−a),
    ρ = exp(H)/2,       f(h) = ρʰ/(h+1)^(3/2).

**Lema.** Hay enteros fijos K≥2 y c≥1 y una constante b>0 con la propiedad siguiente. Poner n=h+c, s=⌊an⌋. Se pueden elegir al menos b·3ˢ f(h) restos distintos de y módulo 3ˢ, todos coprimos con tres. En cada resto elegido se cumplen las dos condiciones.

1. Hay una palabra inversa de n pasos desde y, con s pasos impares, válida para todo y positivo de ese resto. El origen z alcanzado satisface 0<z≤3y. Al incrementar y en 3ˢ se incrementa z en 2ⁿ.
2. Toda palabra inversa legal desde y de longitud ≤h tiene ganancia directa ≤K, definida como 3^(número de impares)/2^(longitud).

La primera condición permite alargar una rama concreta hasta construir un visitante pequeño. La segunda restringe **todas las ramas más cortas** del mismo sitio. Ambas usan las mismas s cifras ternarias.

## Dos cálculos para la prueba

### Palabras y aditivos

Se lee cada palabra desde el sitio hacia sus orígenes. Los bits 0 y 1 invierten por w↦2w y w↦(2w−1)/3, la segunda operación sólo si es entera. Un entero positivo sigue siendo positivo en toda inversión legal. Para el prefijo de i letras, con tᵢ unos, sean

    gᵢ = 3^tᵢ / 2ⁱ,   g₀=1,   Aᵢ = (1/3) ∑_{1≤l≤i, bit l=1} gₗ.

Si el sitio tras las inversiones es zᵢ, entonces y=gᵢzᵢ+Aᵢ. El entero Bᵢ=2ⁱAᵢ se actualiza a 2Bᵢ o 2Bᵢ+3^tᵢ. La integridad de (2ⁱy−Bᵢ)/3^tᵢ fija exactamente una clase módulo 3^tᵢ. También garantiza los pasos intermedios. En efecto, al retroceder en la recurrencia del numerador, la divisibilidad por la potencia de tres del paso anterior se conserva, pues dos es una unidad módulo tres.

A i y t=tᵢ fijos, Bᵢ distingue las palabras. Leyendo la palabra hacia delante, Bᵢ es la suma de 2^pⱼ 3^(t−j) para las posiciones crecientes pⱼ de sus impares, numeradas desde cero y con j=1,…,t. La valoración binaria recupera la primera posición. Se resta el término y se repite. Si varias palabras son legales en el mismo y, sus Bᵢ son congruentes módulo 3ᵗ. Por tanto los valores Aᵢ/gᵢ están separados por al menos uno. En particular, si ∑_{l=1}^i gₗ≤M, caben a lo sumo

    1 + M/(3gᵢ)                                             (1)

de esos prefijos. Es el espaciado usado en [las ramas de un mismo sitio](../revision20261210/CUANTAS_RAMAS_SUPERAN_EL_UMBRAL.md#palabras-con-máximo-de-prefijos-acotado).

### Paseo centrado y extremos

Bajo una ley auxiliar de bits independientes con probabilidad a de uno, Wᵢ=ln gᵢ es un paseo centrado con incrementos acotados. Sea η=ln(a/(1−a))/ln3>0. La probabilidad de una palabra individual de largo i es

    exp(−Hi) gᵢ^η,        exp(−H) 2^(−η)=1−a.             (2)

Usaremos que empezar a distancia u≥0 por debajo de una barrera, mantener todos los valores del paseo a lo sumo en la barrera, y acabar a distancia v≥0 por debajo en una franja de anchura fija, tiene probabilidad a lo sumo

    C (1+u)(1+v) / (i+1)^(3/2).                           (3)

Aquí y en lo que sigue, C puede cambiar entre líneas y es independiente del largo. Para justificar (3), con el paseo empezando en cero y barrera u, pare al salir de [−√i,u]. Elija d constante que acote el valor absoluto de los incrementos. Por esperanza cero, la probabilidad de salir por abajo es ≤(u+d)/√i. El tiempo medio de salida es ≤(√i+d)(u+d)/Var(W₁), aplicando las identidades de primer y segundo momento al tiempo truncado. En detalle, una variable centrada en [−A,B] tiene segundo momento ≤AB por el producto (x+A)(B−x)≥0. Esto da la cota uniforme del tiempo truncado y permite pasar al límite. Por Markov, no cruzar la barrera superior hasta i cuesta O((1+u)/√i). La misma cota vale con los signos cambiados.

Ahora dividir el tiempo en tres bloques de longitud comparable. En el primero aplicar esa cota desde el inicio. En el último, leer en orden inverso y con signos cambiados, usando como margen v más la anchura de la franja. Fijados esos dos bloques independientes, el del centro debe caer en una franja fija. El máximo de una probabilidad binomial es O(1/√i) por Stirling. Multiplicar da (3), aumentando C para longitudes cortas. La versión con barrera inferior se obtiene por cambio de signos.

## Muchas palabras con suma acotada

Considerar palabras de n bits con s=⌊an⌋ unos. Su ganancia final está entre 1/3 y 1 y el peso total de esas palabras bajo la ley auxiliar es ≥c₀/√(n+1) por Stirling. Al menos una rotación de cada palabra mantiene Wᵢ≤0 para todo i, tomando el corte después del máximo parcial. Cada resultado tiene a lo sumo n originales al contar con las rotaciones. Así el suceso E de ese peso y esa barrera tiene probabilidad ≥c₁/(n+1)^(3/2).

Existe una constante M independiente de n tal que al menos la mitad de esa cota se conserva con ∑_{i=1}^n gᵢ≤M. Para verlo, si Wᵢ está en [−l−1,−l] con l≥0 entero, aplicar (3) a los dos tramos antes y después de i. El segundo acaba a distancia ≤ln3 de la barrera. Por independencia de los incrementos y cota uniforme en el punto intermedio,

    E[1_E gᵢ] ≤ C ∑_{l≥0} exp(−l)(1+l)² / [(i+1)(n−i+1)]^(3/2).

Al sumar en i, separar por la mitad da C/(n+1)^(3/2). Basta Markov con M grande. Llámense buenas las palabras conservadas.

## Descontar todos los caminos que llegan demasiado pronto

Elegir K grande después de M, y c con 2ᶜ≥9K/2. Si algún camino legal supera K a más tardar en h, se toma su prefijo v de primer cruce. Sea j≤h su largo y t su peso. Su ganancia G cumple K<G≤3K/2, pues sólo un impar permite subir. Así

    3ᵗ ≤ (3K/2)2ʰ ≤ 2ⁿ/3 < 3ˢ.

Para cada j hay a lo sumo un t. Por (3) con barrera ln(3K/2), el punto final está a distancia acotada de ella. Al dividir por la probabilidad de una palabra en (2), la cantidad de prefijos v es a lo sumo

    C (1+ln K) exp(Hj) G^(−η)/(j+1)^(3/2).               (4)

Una palabra buena w incompatible con el objetivo del lema tiene un cruce v legal en su mismo resto de llegada. Cortar w justo en su t-ésimo uno, en posición i. Los dos prefijos son legales sobre el mismo resto módulo 3ᵗ. Poner l=i−j. Se tiene gᵢ=G·2^(−l)≤1, luego l≥log₂ K. Por (1), fijados v e i, hay a lo sumo C_M/gᵢ prefijos de w admisibles. Cada uno pesa exp(−Hi)gᵢ^η. Su continuación buena hasta n exige mantener la barrera cero y acabar cerca de ella. Por (3) cuesta a lo sumo C(1+l)/(n−i+1)^(3/2), ya que −ln gᵢ≤l ln2.

Multiplicando por (4) y usando (2) y 1/gᵢ≤2ˡ/K, la masa mala para j,l está acotada por

    C_M (1+ln K) (1+l) [2(1−a)]ˡ
    ─────────────────────────────────────────── .
          K (j+1)^(3/2) (n−l−j+1)^(3/2)

Se pueden sumar los cruces con multiplicidad. La suma en j da un factor O((n−l+1)^(−3/2)). Como (n+1)/(n−l+1)≤l+1, la suma en l se controla por la serie de (1+l)^(5/2)[2(1−a)]ˡ. Converge porque a>1/2. La pérdida total es a lo sumo

    C′_M (1+ln K) / [K(n+1)^(3/2)].

Esta estimación es uniforme en c. Elegir K fijo lo bastante grande deja una masa ≥c₂/(n+1)^(3/2) de palabras buenas libres de todo cruce hasta h. Esta es la comparación que permite separar los dos plazos.

## Volver a los sitios

Por (2) cada palabra retenida pesa ≤exp(−Hn). Por (1) y gₙ>1/3 la multiplicidad en un resto de llegada está acotada por 1+M. Se obtienen al menos c₃ exp(Hn)/(n+1)^(3/2) restos distintos. El peso s es positivo y una inversión impar en la palabra impide un destino múltiplo de tres. Dividiendo por 3ˢ≤2ⁿ y recordando que n=h+c, la proporción es ≥b f(h). Un cruce en cualquier representante del resto se habría descontado porque t≤s. Finalmente z=(2ⁿy−Bₙ)/3ˢ≤3y y su incremento es 2ⁿ al avanzar un módulo. Queda probado el lema.

## Control independiente

[El programa](barrera_inversa.py) genera prefijos por el numerador B. Los compara con trayectorias enteras directas, comprueba las multiplicidades y contrasta el descarte por congruencias con inversiones físicas. A h=16, K=3, M=6 se obtienen 6098 restos tras imponer las dos barreras de la palabra, de los que 38 admiten el cruce temprano. [Salida](evidencia_barrera_inversa.txt). Los dos valores pequeños de K y M son un control finito. La prueba elige constantes existenciales y no presupone que esos valores sirvan en todo largo.

```sh
python3 -B barrera_inversa.py --plazo 16 --factor 3 --suma 6 --directo 15
```
