# Ratón, Leonas, Cigarras y Vicuñas · La entrada de veinte pasos y sus extensiones

16 de diciembre de 2026 · [Primera meta](COSTE_ACCESO.md) · [Lean](EntradaOchenta.lean) · [Control](control_plantillas.py) · [Evidencia](evidencia_entradas.txt)

**El ejemplo k=1156437 pertenece a una progresión infinita.** Se obtiene una por cada b≥2. En toda la familia el primer sitio llega a 1 bajo la hipótesis de inducción. Basta un descenso del segundo para resolver el paso completo.

Usamos T(n)=n/2 para pares y (3n+1)/2 para impares en los positivos, continuando tras 1. Los relojes empiezan en cero. Sean k≥0, x=9k+2 e y=9x+2. Bien(k) dice que x e y tienen algún iterado común, con tiempos independientes. Antes(x) supone Bien(l) para 0≤l<k. Bajo esa hipótesis, todo z>0 con 12(z+1)≤x llega a 1 por [la tabla de 87 hojas](FALLO_MENOR.md). A esta desigualdad la llamaremos corte.

## Construcción

Sean b≥2 y l,v,t naturales tales que

    243l+65 = 2^(2b+5)v,
    3^(2b−1)v = 1+2^(7+2b)t,       k = 3^(b+3)t.

Se obtiene una clase de v por los dos módulos coprimos 243 y 2^(7+2b). El menor representante positivo ya da l≥0 y t>0. Sumar el producto de ambos módulos a v aumenta l en 2^(4b+12) y k en 3^(3b+7). Además ν₃(k)=b+3.

Para p=9l+2 y A=9p+2 se cumplen las identidades

    T³(p)=1+2^(2b+2)v,                    T²(A)=2^(2b+3)v−1,
    T^(2b+5)(p)=1+3^(b+1)v,               T^(2b+5)(A)=80+2^(7+2b)·81t,
    T^(4b+12)(A)=x.

En efecto 27p+11=243l+65 da las primeras paridades. En A se continúa la racha impar, usando Tⁿ(2ⁿu−1)=3ⁿu−1. En p se aplica la traslación Tᵈ(z+2ᵈq)=Tᵈ(z)+3^w q, donde w cuenta entradas impares desde el instante 0 hasta d−1. Desde 1 hay b+1 vueltas de dos pasos. Desde 80 se pasa por 40,20,10,5,8,4,2 y se dan b vueltas más. El peso de estos 7+2b pasos es b+1. La traslación da x.

La consulta es estrictamente anterior. En efecto

    128·4ᵇk+27·3ᵇ = 9·27ᵇv,             27ᵇ ≥ 2·16ᵇ.

Al multiplicar k−l por 243·128·4ᵇ queda un término en v de coeficiente 2187·27ᵇ−4096·16ᵇ positivo y un resto 8320·4ᵇ−6561·3ᵇ también positivo.

## Cómo bajar el otro extremo

En b≥5, el primer sitio indicado para p tras 2b+5 pasos cumple el corte. Sustituyendo la identidad para k basta

    81·27ᵇ ≥ 4608·12ᵇ+3100·4ᵇ.

Se comprueba en 5 y se conserva al aumentar b. Para los tres bordes las paridades fijadas por la segunda ecuación dan lo siguiente.

| b | Fecha de p | Sitio | Uso |
|---|---|---|---|
| 4 | 16 | (2+4096t)/3 | Cumple el corte |
| 3 | 20 | 1+432t | Cumple el corte |
| 2 | 20 | k+1 | Con k impar basta dividir por dos |

Queda b=2 con k par. En general, para k=81u par positivo tomar la consulta de índice 16u<k. Su primer extremo 144u+2 alcanza 54u+1 en tres pasos y cumple el corte. El segundo alcanza 243u+4 en cuatro y T(k+1) en cinco. Así Antes(x) implica que k+1 llega a 1. La paridad impar ya se resolvía directamente para todo k=81u positivo.

En todos los casos p llega a 1 bajo Antes(x). La hipótesis Bien(l) transfiere esa llegada a A y la identidad de entrada la transfiere a x. Si y alcanza el corte se obtiene Bien(k). La llegada de y al corte no se ha demostrado para toda la clase.

## El testigo

Para b=2 el primer v=360979 da t=4759, k=1156437 y l=760581. La familia sigue con incrementos 3¹³ y 2²⁰ en k y l, respectivamente.

    T²⁰(61607081)=10407935=x,    T²¹(6845231)=578219,
    T³⁹(93671417)=594104.

Ambos valores pequeños cumplen el corte. El [cálculo de distancia](COSTE_ACCESO.md#testigo-y-controles) prueba por búsqueda la minimalidad de los veinte pasos para esta primera meta concreta. A veinte pasos por extremo el ejemplo aún queda pendiente en el [grafo](GRAFO_ANTERIORES.md).

La [otra entrada](PLAZO_OCHO.md) permite graduar el coste. Allí se detalla la reproducción conjunta. El control recorre cuatro términos de cada progresión para 2≤b≤100 y vuelve a calcular cada órbita sin usar la fórmula de traslación.
