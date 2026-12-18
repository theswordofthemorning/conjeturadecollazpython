# Vicuñas · Cifras ternarias adicionales aun fijando el reloj

18 de diciembre de 2026 · [Conteo desde una raíz](ENTRADAS.md) · [Convenciones de inversiones](CILINDROS.md)

## 1. El problema al fijar la progresión de la fuente

El atajo T lleva x a x/2 en par y a (3x+1)/2 en impar. Leer en sentido inverso los pasos P e I, con bits justos. Sean eᵢ las distancias entre I sucesivas, contando desde la fecha 0 hasta la primera I. Son independientes de ley P(eᵢ=l)=2^(−l) para l≥1. Poner

    D_r=Σ_{i=1}^r eᵢ,     B_r=Σ_{i=1}^r 3^(i−1)/2^Dᵢ,     Z=lim B_r en ℤ₃.

Un camino con r impares que termina al invertir el impar r pide al destino y la congruencia y≡B_r mod 3ʳ. Si además se prescribe la fuente x módulo 3ᵐ, la condición se convierte en

    y ≡ B_r + 3ʳ x / 2^D_r    mod 3^(r+m).                            (1)

La precisión extra importa. A D_r fijo el cambio en (1) es una traslación determinista en las cifras altas, pero todavía se necesita controlar B_r a esa precisión.

Escribir π para Haar de probabilidad en ℤ₃ y ρ para la densidad de Z. Se representa una ley de restos por su densidad constante en cada cilindro, respecto de π. La norma L¹ de la diferencia de dos de esas densidades es la suma de diferencias absolutas de masas. Usamos la [mezcla conjunta, Weaver 5 v3, teorema 1](https://rstation.ai/problems/collatz/papers/5/v3). Para cualquier A>0 la distancia de la ley conjunta de (D_r,B_r mod 3ʳ) a su promedio en las fibras con D_r y B_r mod 3ˡ fijos es O_A(l^(−A)) para 1≤l≤r. El orden de los huecos de su fórmula afín es el inverso del usado aquí. Invertir su lista conserva el peso y el total de la ley conjunta. Es una entrada analítica externa, también usada en [Weaver 9 v2, teorema 18](https://rstation.ai/problems/collatz/papers/9/v2) para la precisión ordinaria.

**Resultado.** Fijar C,L>0 y ε>0. Si d es entero con |d−2r|≤C√r y 0≤m≤L log(r+1), la densidad de (1) condicionada a D_r=d se aproxima a ρ en L¹ con error

    O_{C,L,ε}(r^(−1/2+ε)),

uniformemente en el resto de x. El logaritmo en el límite de m puede tomarse en cualquier base fija mayor que uno cambiando L.

## 2. Deshacer un salto geométrico

Trabajar en un único módulo 3ᴿ con R=r+m, incluso al variar el número de impares considerados. Sea P_j(d) la medida de B_j en ese módulo con D_j=d, sin renormalizar. Sea τ_t la traslación por t y definir

    C_{j+1}(d)=τ_{−3ʲ/2ᵈ} P_{j+1}(d).

Al agregar el siguiente impar, su término en B sólo depende del **nuevo total** d y de j. Por tanto

    C_{j+1}(d) = Σ_{l≥1} 2^(−l) P_j(d−l),
    P_j(d) = 2 C_{j+1}(d+1) − C_{j+1}(d).                              (2)

La segunda igualdad es exacta. Las medidas de reloj imposible valen cero. El promedio en las fibras de profundidad l es convolución por la uniforme del subgrupo 3ˡℤ₃ y conmuta con cada traslación.

Denotemos por E_l el promedio. Tomar la norma de (Id−E_l) en (2) y sumar sobre d. Al deshacer m saltos la pérdida es a lo sumo 3ᵐ. Aplicando la mezcla conjunta al nivel R resulta

    Σ_d ∥(Id−E_l)P_r(d)∥₁ ≤ C_A 3ᵐ l^(−A),       1≤l≤r.                (3)

Ahora se fija un d central. Su masa es

    π_r(d)=binom(d−1,r−1)2^(−d) ≫_C r^(−1/2)

por Stirling. Elegir l=⌊r^β⌋ con 0<β<min(ε,1/4). Tras dividir por la masa de d en (3), el error es menor que cualquier potencia inversa prefijada de r tomando A suficiente. La traslación de (1) no cambia la parte promediada porque es nula en las primeras l cifras.

## 3. Las primeras cifras

A precisión l, el valor lo decide B_l. Para las primeras l distancias, de suma s, el cociente de probabilidades entre la ley condicionada y la ley libre es

    π_{r−l}(d−s) / π_r(d).

La masa libre con s>4l es exponencialmente pequeña en l por la cola de las geométricas y la condicionada pierde a lo sumo un factor O_C(√r). En s≤4l se puede quitar cada distancia z una a una de los totales (n,D). La razón por esa distancia es

    π_{n−1}(D−z)/π_n(D)
       = 2ᶻ (n−1) (D−n)_{z−1} / (D−1)_z,

donde los subíndices son factoriales descendentes. Todos los numeradores y denominadores en las z razones, salvo el factor de dos, son respectivamente r+O_C(√r+l) y 2r+O_C(√r+l). Los factores con su dos valen 1+O_C(r^(−1/2)). Hay a lo sumo 4l en total. Por ello la razón completa es 1+O_C(l/√r). Queda acotada en L¹ la diferencia de los promedios a precisión l.

Para la ley libre, ∥ρ−E_l ρ∥₁=O_A(l^(−A)) por la misma mezcla conjunta, sumando antes en el reloj y dejando la precisión superior tender a infinito. A cada precisión n, B_n coincide con Z en sus primeras n cifras y sus promedios convergen en L¹ a ρ. Esto completa la demostración. El paso exacto (2) evita suponer que una estimación hasta la cifra r controla por sí sola las cifras siguientes.

## 4. Palabras binarias con una restricción en el extremo

Una variante útil fija el largo h y el número de impares w de una palabra justa. Sea |w−h/2|≤C√h. En un número fijo J de letras finales en el orden inverso se permite fijar cualquier patrón compatible y en la fuente un resto módulo 3ᵐ para m fijo. La distribución del destino obtenida recorriendo la palabra hacia delante desde esos trits de fuente, con los restantes trits uniformes, tiende a ρ en L¹.

En efecto, quitar las J letras prescritas deja una palabra uniforme de largo h−J y peso w′=w+O(J). El sitio que resulta de las J letras hacia delante está en una clase fija de profundidad m más el número de impares prescritos, con Haar uniforme en ella. Separar también los l pares finales de la palabra restante en sentido inverso. La cola l≥b cuesta a lo sumo (1−w′/(h−J))ᵇ por muestreo sin reemplazo. Para l fijo, los w′ huecos hasta los impares son uniformes entre composiciones de h−J−l en w′ partes positivas. Es la ley de las geométricas condicionada al total. Los pares sólo dividen por dos la coordenada que se transportará desde la fuente y conservan su precisión. Aplicar el resultado del apartado 1 y después hacer crecer b.

La estimación se refiere al promedio en palabras con reloj y peso dados. No afirma uniformidad de los trits para una sola palabra ni para una fuente que se fije como entero en todas las precisiones.
