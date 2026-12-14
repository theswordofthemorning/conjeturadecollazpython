# Reuniones explícitas en las 96 familias, para cada plazo del menor

[Primera construcción en la 27](FAMILIA_726.md) · [Protección del inicio](INICIO_TERNARIO.md) · [Programa](inicio_ternario.py) · [Valores exactos](evidencia_inicio_ternario.txt)

**Resultado.** Para cada fila r entre 1 y 96 y cada entero J≥5, se da una fórmula que produce infinitos miembros m de la fila y un miembro menor a en cada caso. Usando T par n/2 e impar (3n+1)/2 sobre positivos, las primeras reuniones cumplen

    H_(J+1)(m) = I ≤ 18J+17,      H_J(m) > ⌊log₂ m⌋.

Aquí H_J es el menor i≥0 con Tⁱ(m)=Tʲ(a) para algún menor de la misma fila y j≤J. Un mínimo vacío se cuenta como infinito. Con un paso más del visitante el tiempo I del mayor es fijo en toda la familia construida. Con el presupuesto anterior se excluyen intervalos arbitrariamente largos. La prueba es independiente de que se llegue al 1.

El [argumento anterior](UN_PASO_MAS.md) daba un inicio por existencia a partir de J=35. Aquí se construye cada entero sin usar una estimación asintótica. Para J=64 las 96 filas dan 13 valores de I entre 677 y 742. Se recupera I=726 en la fila 27. No se afirma que sean los menores tiempos posibles al variar la construcción.

## 1. Las fechas y el resto del sitio de encuentro

Como en [la desigualdad inicial](INICIO_TERNARIO.md), F(k)=r+96k, p=T⁵(r), g=1+S₅(r), q=3ᵍ y P=T⁵(F(k))=p+qk con 1≤p≤q. S cuenta salidas impares. Fijar

    D=J−4,      N=D+g,       B=(3/2)^(D−1).
    y₀ = el resto de (p+1)·3ᴰ·2^(−D)−1 mod 3ᴺ en [0,3ᴺ).

Es positivo y congruente con 2 módulo 3. Retroceder desde y₀ los N−1 [bloques ternarios](UN_PASO_MAS.md#llegar-al-resto-de-y-por-bloques-breves) de un impar seguido de 2, 4 o 6 pares. En sentido inverso, según el resto del sitio módulo 9 sea 2, 5 u 8, se toman respectivamente 2, 4 o 6 duplicaciones y una inversión impar. Se llega a x₀≡2 mod 3 en b pasos. Se cumple

    3(N−1) ≤ b ≤ 7(N−1),
    Tᵇ(x₀+3·2ᵇc) = y₀+3ᴺc           para c≥0.

Definir G=2ᵇ/3^(N−1) y tomar el menor h≥1 con (3/2)ʰ>G. Poner

    u=J−5+h,       I=5+u+b,        λ=(3/2)ᵘ/G.

Cada bloque contribuye a G entre 8/3 y 128/3. Por tanto h≤10(N−1), u≥D y

    I=J+h+b ≤ J+17(N−1) ≤ 18J+17,      B<λ<(3/2)B.

La última desigualdad es estricta porque (3/2)^(h−1)=G es imposible al comparar las potencias de dos y tres.

## 2. Cómo elegir el miembro de la fila

Elegir L≥4J+24. Más generalmente basta L≥1 con (3/2)ᴸ≥2^(2J+11). Las potencias negativas en los restos son inversos modulares. Calcular

    c₀ = resto de −(y₀+1)·3^(−N) mod 2ᴸ,       x₁=x₀+3·2ᵇc₀,
    Q = 2^(b+L)·q·3^(J+1).

Tomar el único v en [Q,2Q) tal que

    v ≡ (x₁+1)·3^(−u) mod 2^(b+L),
    v ≡ (p+1)·2^(−u) mod q·3^(J+1).

Los módulos son coprimos. Por último

    P=2ᵘv−1,     k=(P−p)/q,      m=F(k).

Así k es entero positivo divisible por 3^(J+1). Las primeras u salidas desde P son impares. Al paso 5+u del mayor se tiene x=3ᵘv−1, que es x₁ módulo 2^(b+L) y también módulo tres. Se cumple x≥x₁ porque x₀<3·2ᵇ por la fórmula de los bloques y y₀<3ᴺ. Por tanto

    x=x₀+3·2ᵇc,    c≥0,    c≡c₀ mod 2ᴸ,
    Tᴵ(m)=y=y₀+3ᴺc,        2ᴸ divide y+1.

Aumentar L produce miembros distintos porque se duplican los extremos del intervalo de v.

## 3. Un menor que llega en J+1 pasos

En un bloque de un impar y f pares se pasa de z a (3z+1)/2^(f+1). En la coordenada z+1 la pendiente es ≤3/8 y se suma 1−2^(−f). Por suma geométrica

    λ(P+1) ≤ y+1 < λ(P+1)+2 < (3/2)B(P+1).

Para la última desigualdad, (3/2)B−λ≥2^(−u−b) por los denominadores y P+1≥2^(u+b+1). Por la elección de y₀ se obtiene

    w=2ᴰ(y+1)/3ᴰ−1,     0<w<P,     w≡p mod q.

Así a=F((w−p)/q) es un menor. Cinco pasos lo llevan hasta w. Los D siguientes son impares y lo llevan a y. Se han usado 5+D=J+1 pasos propios.

**En qué casos basta la parte binaria.** Esta reducción estricta vale en toda la subprogresión que impone las u salidas impares desde P y las b paridades de los bloques, siempre que P+1≥2^(u+b+1). En efecto, x es automáticamente 2 módulo tres. Sus b paridades fijan x≡x₀ mod 2ᵇ, de modo que x=x₀+3·2ᵇc. El c es no negativo por x≥x₀ o por la positividad de y y el hecho de que y₀<3ᴺ. No hace falta imponer la clase ternaria de k ni la cola de L pasos para conseguir un menor. Esas condiciones sirven para separar los tiempos.

## 4. Por qué no llegan antes

Para el visitante a′<m de la misma fila escribir P′=T⁵(a′)<P. Hasta el final de la subida de u impares, [la protección inicial](INICIO_TERNARIO.md#contar-desde-los-números-de-origen) excluye j entre 5 y J+1, ya que 3^(J+1) divide k.

En los bloques, todos los sitios anteriores a y son ≥2y. Hacia atrás una primera duplicación duplica y cada bloque completo multiplica al menos por dos. Por tanto en ese tramo, incluso desde P′ con D pasos o menos, nadie alcanza esos sitios. El techo del valor más uno es (3/2)ᴰ(P′+1), mientras 2y+1>(3/2)ᴰ(P′+1) por y+1>B(P+1) y y grande. En y aún es imposible una llegada con D−1 pasos o menos desde P′.

Las L salidas tras y son impares. Después, en cada paso libre el valor más uno conserva al menos su mitad. Hasta el tiempo

    C=I+⌊L log₂ 3⌋

inclusive, todos los valores desde y son ≥y, y por tanto siguen fuera del alcance de P′ con D−1 pasos o menos. Para un visitante con j<5 que llegara en i≥j, extender la visita a su quinto paso daría P′ en un sitio del mayor entre 5 y C siempre que i≤C−5. Todos esos sitios valen al menos P. Si i<j<5 la visita se prolonga hasta el paso 5 del mayor y se aplica (1) de la nota inicial con v=0. Esto cubre las entradas cortas y prueba

    H_(J+1)(m)=I,         H_J(m)>C−5.

Cuando J≥14 se puede incluso conservar C. Para j<5 se tiene Tʲ(a′)≤32P′ y y>32P porque B≥(3/2)⁹>32. Esta mejora incluye el ejemplo de la fila 27 con L=200.

De Q≤v<2Q, 1≤p≤q y la fórmula de m se deduce

    I+L ≤ ⌊log₂ m⌋ ≤ I+L+2J+6 ≤ C−5.

En efecto, 2^(u+b+L)·3^(J+1)−2 ≤ k < 2^(u+b+L+1)·3^(J+1). La cota resulta al sustituir en r+96k y usar 3^(J+1)<4^(J+1). La última comparación viene de la elección de L. Esto termina la prueba.

## 5. Cuántos se pueden garantizar en una octava

Fijar K, trabajar en [2ᴷ,2^(K+1)) y poner L=4J+24, R=2J+6, n=K−I−L−R≥1. Elegir s≤n con 3ˢ≥2ⁿ. Entonces hay al menos

    ⌈binom(n,s)/n⌉ · ⌊2ᴿ/3^(J+2)⌋                              (1)

miembros de la fila con H_(J+1)=I y H_J>K+⌊s log₂ 3⌋−n.

En efecto, imponer al mayor las mismas paridades hasta I+L y continuar por n salidas con s impares y pendientes de todos los prefijos ≥1. Una rotación tras el mínimo parcial del logaritmo de la pendiente produce una palabra así. Cada resultado tiene a lo sumo n originales. La pendiente total de esa prolongación es 3ˢ/2ⁿ. En el tramo posterior a los L impares se conserva como mínimo el valor más uno previo multiplicado por la pendiente, por (2) de [la nota inicial](INICIO_TERNARIO.md#la-desigualdad). Quedan R bits libres de la octava. Se pueden admitir R+5+⌊s log₂ 3⌋−n pasos libres sin bajar de y, pues (3/2)ᴸ≥2^(R+5). La reserva de cinco cubre j<5.

Cada palabra selecciona un resto de k módulo 2^(K−R−5), pues el quinto sitio es p+qk con q impar y cada nueva paridad fija otro bit. Se exige además k≡0 mod 3^(J+1). Para m el módulo combinado es 2^(K−R)3^(J+2). De ahí el segundo factor de (1). Las clases son disjuntas. El tamaño P+1≥2^(u+b+1) se cumple holgadamente en la octava elegida, pues P≥m/32 y K≥I+L+R+1.

En la fila 27, J=64 y K=2048 se obtiene n=908. Con s=573 hay más de 2^876 miembros con H_65=726 y H_64>2048. Con s=908 se garantizan al menos 704720017 con H_65=726 y H_64>2579. Son cotas por recuento, sin enumerar enteros de 2049 cifras binarias. El resultado de [masa de los comienzos](MASA_COMIENZOS.md) permite aumentar (1) contando también las clases ternarias protegidas distintas de cero.

## Evidencia y formalización

El [programa](inicio_ternario.py) construye 96 ejemplos por plazo, verifica los sitios por dos implementaciones enteras y, hasta J=14 en el ensayo, invierte desde los sitios para excluir reuniones anteriores. Los bloques, el visitante y los límites de crecimiento se verifican en [UnPasoMas.lean](UnPasoMas.lean). La protección inicial está en [InicioTernario.lean](InicioTernario.lean). La elección del parámetro por congruencias, el ensamblaje de los intervalos de tiempo y la cuenta tienen prueba escrita. El resultado cubre subfamilias infinitas. Sigue abierta la reducción de todos los miembros de una fila.

```sh
python3 -B inicio_ternario.py --plazos 5 6 7 10 14 27 35 64 68 128 --directo 14 --tabla 64
```
