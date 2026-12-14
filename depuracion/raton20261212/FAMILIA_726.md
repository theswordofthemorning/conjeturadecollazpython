# Una familia explícita con primera reunión en 726 y 65

[El paso de 64 a 65](UN_PASO_MAS.md) · [Certificado por dos métodos y generador](familia_726.py) · [Tres ejemplos exactos](evidencia_familia_726.txt)

Para T par n/2 e impar (3n+1)/2, en la fila F(k)=27+96k definimos H_J(m) como el primer reloj i desde m en que llega algún a<m de la misma fila con j≤J. El mínimo vacío vale infinito. Se construye un m por cada entero L≥200, con

    H_64(m) > 726+⌊L log₂ 3⌋ ≥ ⌊log₂ m⌋,        H_65(m)=726.

El visitante de la fórmula es menor, es de la fila 27 y tarda exactamente 65 pasos. Para L=200 el corte de la lista es 1030. Se excluyen reuniones con j≤64 hasta el paso 1042 inclusive, de modo que el paso extra del visitante le ahorra al mayor al menos 317 pasos si ambos plazos dan reuniones. El resultado une miembros de la [lista de la fila](LISTA_FAMILIAS.md) con miembros menores. Sigue abierta la conexión de la lista entera.

La prueba combina identidades para todo L y un certificado exhaustivo finito **independiente de L**. Se describen por separado. Para este ejemplo ya no se necesita el argumento de densidad que da el comienzo de la [construcción general](UN_PASO_MAS.md#ajustar-el-tamaño-sin-perder-la-protección-inicial).

**Actualización.** La [protección por divisibilidad del índice](INICIO_TERNARIO.md#la-desigualdad) certifica la exclusión inicial en Lean sin las dos búsquedas, que se conservan como contraste. La [fórmula para todas las filas](FAMILIAS_EXPLICITAS.md) reproduce los tres números de la primera instancia y da el mismo I=726 en la fila 27 para J=64.

## 1. Bajar la pregunta a partir del quinto paso

Las salidas de F(k) hasta el quinto sitio son

    27+96k, 41+144k, 62+216k, 31+108k, 47+162k, 71+243k.

Sea P=71+243k. Los cinco sitios anteriores de todo miembro menor son <P. Elegiremos P en la clase

    P≡71 mod 3⁷⁰,     P≡−1 mod 2⁸⁰.

El menor positivo P₀ de esta clase figura al comienzo de la [evidencia](evidencia_familia_726.txt). Las primeras 80 salidas desde P son impares. Escribimos Yᵥ=(3/2)ᵛ(P+1)−1 para sus sitios.

Si hay un encuentro i<5 y j≤65, al prolongarlo hasta i=5 el visitante habrá dado como máximo 70 pasos. Si tiene menos de 5, su valor es <P. En otro caso debe alcanzar P desde un P′=71+243l<P en d≤65 pasos. Para i=5+v con 1≤v<60, basta excluir las llegadas a Yᵥ desde P′ con d≤60, pues el visitante ya consumió cinco pasos. En el primer v con una llegada de este tipo, el último paso del visitante desde P′ tendría que ser par. Una salida impar usaría el único predecesor impar Yᵥ₋₁ y daría una llegada anterior. El caso d=0 es imposible por tamaño.

## 2. Un solo representante verifica toda la clase

Basta excluir las llegadas para P₀. En efecto, para una palabra inversa de largo d con s salidas impares, retroceder desde Yᵥ da un candidato Z(P). Al variar P en múltiplos de 2⁸⁰3⁷⁰ la diferencia inicial en Yᵥ tiene al menos 70 factores tres. La palabra conserva su legalidad y al final conserva el resto módulo 243, pues d≤65. Si es legal en un P también lo es en P₀ y allí da un entero positivo.

La pendiente de Z respecto de P es λ=2^(d−v)3^(v−s). Si λ≥1 y Z(P)<P, entonces Z(P₀)<P₀. Si λ<1, se usa Z(P₀)+1≤λ(P₀+1). En cada inversión impar el valor más uno se multiplica por 2/3 y en la par queda por debajo de su doble. Así también en este caso Z(P₀)<P₀.

**Certificado finito.** Se recorren las dos entradas posibles 2z y (2z−1)/3 cuando ésta es entera. Para v=0 se parte de P₀ con 65 pasos disponibles. Para 1≤v≤59 se parte de 2Yᵥ con 59, usando P₀ en Yᵥ. Dos programas dentro de [familia_726.py](familia_726.py) excluyen todo origen que sea 71 módulo 243 y menor que P₀.

- El recorrido directo examina 200517 nodos. Con D pasos disponibles se poda si 2ᴰ(z+1)≥3ᴰ(P₀+1), pues T(a)+1≤(3/2)(a+1). Tras un múltiplo de tres sólo se puede duplicar y se seguirá en múltiplos de tres.
- El recorrido por niveles examina 267318 nodos. Usa Z=(2ᵈYᵥ−B)/3ˢ y actualiza B a 2B o 2B+3ˢ. Para un largo final máximo D, todo camino que amplíe el actual hasta largo e≤D tiene peso a lo sumo s+e−d y aditivo en numerador ≤3ᵉ−2ᵉ. Puede podarse si 2ᴰYᵥ≥3^(s+D−d)P₀+3ᴰ−2ᴰ. Tras dividir por 2ᴰ, la cota derecha crece con D y por ello cubre también los finales anteriores.

Ambos métodos terminan sin candidatos. La verificación se limita a la ventana inicial. La traslación de arriba es la que cubre todos los P de la clase.

## 3. El recorrido completo

Imponer 413 salidas impares desde P. Al paso 418 del mayor se llega a x=(3/2)^413(P+1)−1. Para todo v entre 60 y 413, Yᵥ supera cualquier Tᵈ(P′) con d≤60 por la desigualdad de crecimiento y P′<P. Junto con el certificado, esto excluye los encuentros con j≤65 hasta 418.

Sea y₀ el resto mínimo no negativo

    y₀ ≡ 72·3⁶⁰·2^(−60)−1 mod 3⁶⁵.

Retroceder desde y₀ por los 64 [bloques de la tabla ternaria](UN_PASO_MAS.md#llegar-al-resto-de-y-por-bloques-breves). Se obtiene un x₀ congruente con 2 módulo tres. El largo b es 308, con 25, 20 y 19 bloques de 2, 4 y 6 divisiones. Para cualquier c≥0,

    x=x₀+3·2^308 c    implica    T^308(x)=y=y₀+3⁶⁵c.

La construcción siguiente impone esa forma de x. El paso de llegada es 418+308=726. Todos los sitios en los bloques anteriores a y son al menos 2y por la regla de inversión de los bloques.

Sean B=(3/2)^59 y λ=(3/2)^413·3⁶⁴/2^308. La comparación por enteros da

    B < λ < (3/2)B,     (3/2)B−λ > 1.

En cada paso directo el valor más uno se multiplica por 3/2 en el impar y se transforma en su mitad más 1/2 en el par. Por tanto

    λ(P+1) ≤ y+1 ≤ λ(P+1)+(3/2)^308 < (3/2)B(P+1).

En la última desigualdad basta P+1≥2^413. Antes de y, los sitios desde x valen al menos 2y y superan cualquier llegada desde P′ en d≤60. En y todavía se excluye d≤59. Los visitantes con j<5 también quedan por debajo. Por la congruencia de y,

    w=2⁶⁰(y+1)/3⁶⁰−1 ≡ 71 mod 243,    0<w<P.

Así a=27+96·((w−71)/243) es un menor de la fila. Cinco pasos llegan a w y sesenta impares a y. Esto prueba H_65(m)=726.

## 4. Fórmula para cada L y cola sin encuentros cortos

Fijar L≥200. Tomar c₀ mínimo no negativo con y₀+1+3⁶⁵c₀≡0 mod 2ᴸ. Definir x₁=x₀+3·2^308 c₀ y Q=2^(308+L)3⁷⁰. Elegir el único v en [Q,2Q) determinado por

    v ≡ (x₁+1)·3^(−413) mod 2^(308+L),
    v ≡ 72·2^(−413) mod 3⁷⁰.

Las potencias negativas significan inversos en el módulo indicado. Poner

    P=2^413 v−1,        m=27+96·((P−71)/243).

P pertenece a la clase del certificado. Se tiene x=3^413 v−1≡x₁ módulo 2^(308+L) y también módulo tres. Además x≥x₁, pues x₀≤2^308 y₀/3⁶⁴<3·2^308 y c₀<2ᴸ. Así x es de la forma requerida con c≡c₀ módulo 2ᴸ. Por tanto y+1 es divisible por 2ᴸ.

Las L salidas siguientes son impares y hacen crecer el valor más uno por (3/2)ᴸ. Por Q≤v<2Q, 2¹¹⁰<3⁷⁰<2¹¹¹ y P/4<m<P se tiene

    726+L ≤ ⌊log₂ m⌋ ≤ 726+L+111.

Después de esas L salidas, cada paso libre conserva al menos la mitad del valor más uno. Durante los siguientes D=⌊L log₂ 3⌋−L pasos, el valor más uno nunca baja de (y+1)(3/2)ᴸ/2ᴰ≥y+1. Como 3²⁰⁰≥2³¹¹ y L≥200, se tiene D≥111. Esto excluye los encuentros con j≤64 hasta 726+⌊L log₂ 3⌋ inclusive. La longitud de la espera excluida crece con L aun después del corte. Como Q se duplica al aumentar L en uno, los intervalos de v son disjuntos y la fórmula da infinitos miembros distintos.

## Reproducción

```sh
python3 -B familia_726.py --longitudes 200 201 512
```

El [módulo de Lean](UnPasoMas.lean) contiene la construcción por bloques, el visitante por racha impar y la cota general de crecimiento. La exclusión inicial se certifica por cálculo entero y prueba escrita. Las tres instancias grandes son controles adicionales de la fórmula.
