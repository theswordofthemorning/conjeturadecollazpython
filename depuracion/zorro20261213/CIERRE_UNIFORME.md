# Ratón, Leonas, Cigarras y Vicuñas · Cierre para todo paso impar

17 de diciembre de 2026 · C258, B249 y A248 · [Cola del primer código](COLA_CODIGO.md)

## C258 · Dar más de h pasos sin fijar el exceso

Misma población, mapa y fechas que en [C257](COLA_CODIGO.md#c257--el-orden-de-la-cola). T divide al par por dos y transforma al impar en (3x+1)/2, incluso tras 1. En cada franja 2^h≤p<2^(h+1) considerar los p≡3,5,7 módulo 8. Desde 81p+20 se cuentan los pasos de T y se permiten las cuatro bajadas gratuitas en cada fecha. Sea B(h,C) el número de esos p sin hoja de código distinguido inferior a 2p+1 hasta h+C incluido. Los enteros C≥0 pueden depender de h.

**Existen constantes absolutas positivas a,b,L tales que, si h≥L·2^C,**

    a · 2^(βh−b·2^C) / h^(3/2) ≤ B(h,C) ≤ (1/a) · 2^(βh) / h^(3/2),
    β = H₂(log₃ 2).

En particular, si 2^C=o(h), entonces log₂ B(h,C) / h → β. Por ejemplo vale para C=⌊(log₂ h)/2⌋. La conclusión conserva el exponente. Las dos cotas pueden separarse por un factor creciente. El exceso ⌊h/5⌋ queda fuera. Estos fallos son del código propio y no excluyen una conexión a otro lector elegido.

## B249 · Cierre sin elegir el peso de la palabra central

Para C≥0 tomar D=2^(C+4), R=128D, m=4R y k=m+R. **Para cada inicio positivo B y cada paso impar positivo d existe 0≤j<2^k con**

    T^(k+C)(B+dj) ≡ 11 módulo 16.                                             (1)

La diferencia con el [primer cierre](COLA_CODIGO.md#cierre-en-un-número-fijo-de-cifras) es que aquí se admite directamente el paso fijado por la trayectoria. La prueba da un k suficiente grande. No se afirma que sea el menor.

### Intervalos vacíos para potencias consecutivas

Sea N=2^m, M=DN y G el conjunto de residuos x módulo M con T^(m+C)x≡11 módulo 16. Usamos un representante positivo. Como en el primer cierre, sobre cada clase módulo 2^(m+C) hay exactamente un buen residuo. En particular |G|=M/16.

Llamar malo a un paso impar u si para algún inicio la progresión de N términos y paso u evita G. Mostraremos que, para cada d impar, al menos uno de los R pasos d·3^j con 0≤j<R es bueno. Si fallasen todos, para cada j habría un intervalo circular Iⱼ de N residuos consecutivos que evita (d·3^j)^(-1)G.

Tomar X uniforme módulo M. Para 0≤i<R contar el suceso

    3^i X pertenece a I_(R−1−i).

Cada uno tiene probabilidad δ=N/M. Si X pertenece a (d·3^(R−1))^(-1)G no se da ninguno, así que hay probabilidad de ausencia al menos 1/16.

Para dos tiempos a distancia l>0 poner q=3^l. El primer punto es uniforme y el segundo se obtiene multiplicándolo por q. En un intervalo levantado de N enteros consecutivos, los productos caen en un tramo de longitud a lo sumo qN. Toca a lo sumo qN/M+2 copias del segundo intervalo. Cada copia recoge a lo sumo N/q+1 productos. Además q²≤N por la elección de m. De aquí

    Pr(ambos) ≤ (qN/M+2)(N/q+1)/M ≤ δ²+5δ/q.

[CierreUniforme.par y suficiente](CierreUniforme.lean) comprueban las desigualdades aritméticas. El número Z de sucesos tiene media Rδ y varianza a lo sumo Rδ(1+10Σ_{l≥1}3^(−l))=6Rδ. Por tanto Pr(Z=0)≤6/(Rδ)=6/128<1/16, contradicción.

### Usar el paso en el mismo origen

Elegir un exponente j<R que dé un paso bueno. Al variar 0≤a<2^R, el argumento B+da recorre los residuos módulo 2^R. Existe un a para el cual las R primeras paridades tienen exactamente j impares. Al variar 0≤v<N,

    T^R(B+d(a+2^R v)) = T^R(B+da) + d·3^j v.

El paso bueno alcanza G, probando (1). [Lean](CierreUniforme.lean) comprueba la identidad y el límite de índice. El argumento de segundo momento y la elección de una palabra de peso j son escritos. [Axiomas](evidencia_lean_cierre_uniforme.txt).

## Constantes uniformes para la cola

Seguir la [construcción de la cota inferior](COLA_CODIGO.md#un-comienzo-alto-y-un-tramo-de-peso-prescrito). Aquí se escribe D₀=3K+3 para la longitud del comienzo de K bloques y t=k+C para el tramo final. El tramo central tiene longitud n=h−D₀−k. En vez de ajustar el peso a una congruencia, tomar W=⌈θn⌉, θ=log₃2. La suma centrada final está en [0,1). La masa con todos los prefijos no negativos es al menos c(n+1)^(−3/2), con c absoluto para n grande. El paso al variar las últimas k cifras es impar, por lo que (1) se aplica a cada palabra central.

Hay que controlar el coste de proteger todas las continuaciones finales en [la suma de ventanas](COLA_CODIGO.md#suma-sobre-las-posiciones-con-el-mismo-comienzo-y-final). Detallamos la dependencia en t.

* Para i≤n la cota anterior se aplica con altura final menor que uno. Su constante es absoluta.
* Para n<i≤n+t+4 se tiene z≤t+5. Si A>t+4 y n≥2(A+t+6), la longitud ℓ=A+z cubre el sufijo y deja un prefijo de longitud al menos n/2. En la prueba citada no hace falta el factor del último tramo. Por condicionamiento y suma sobre las continuaciones el coste adicional es a lo sumo un factor (t+4)·(2/(1−θ))^(t+4), aparte de una constante absoluta.

Así, para ρ=max(θ,2−2θ)<1, la probabilidad eliminada es a lo sumo una constante absoluta por

    (n+1)^(−3/2) · [1+(t+4)(2/(1−θ))^(t+4)] · Σ_{z≥0} (A+z+2)^6 ρ^((A+z)/5).

La serie es O((A+2)^6 ρ^(A/5)). Tomar A=⌈a₀(t+1)⌉ con a₀ absoluto suficientemente grande deja menos de la mitad de la masa inicial, simultáneamente en todos los t. Basta después K=10(A+t+5). Se cumple 2K+5≥A y (9/8)^10>3, de modo que el factor de altura del comienzo compensa (2/3)^A·3^(−t−4). Se aplica entonces el [control de las hojas reales](COLA_CODIGO.md#vuelta-a-las-hojas-y-al-índice-real).

En total D₀+k=O(2^C) con constante absoluta. Tomando h≥L·2^C se aseguran n grande y la condición anterior de longitud. Cada palabra restante, de masa O(2^(−βn)), aporta un p distinto en la franja mediante (1). Sustituir n=h−O(2^C) da la inferior. La superior usa sólo las h primeras paridades como en B248.

## A248 · Contraste con todos los pasos impares

[Programa](control_cierre_uniforme.py) · [Evidencia](evidencia_cierre_uniforme.txt) · [Cruces](cruce_cierre_uniforme_20261217.jsonl)

En la tabla k es el número de bits libres ensayado directamente, sin el prefijo de R cifras de la prueba. Se vota una vez por cada d impar módulo 2^(k+C+4). F pide que d sirva con **todos** los inicios para N=2^k intentos y tiempo k+C. G permite d o 3d, con al menos uno que sirva para todos los inicios. La intersección es F. Las columnas son los fallos individuales y los conjuntos. Se mantiene la misma ley relativa al respectivo módulo, que aumenta al pasar de k a k+1.

| C | k | Pasos | Fallan en F | Fallan en G |
|---:|---:|---:|---:|---:|
| 0 | 9 | 4096 | 4 | 0 |
| 0 | 10 | 8192 | 0 | 0 |
| 1 | 9 | 8192 | 12 | 8 |
| 1 | 10 | 16384 | 4 | 0 |
| 2 | 9 | 16384 | 34 | 18 |
| 2 | 10 | 32768 | 10 | 6 |

En C=1 la ventaja G−F pasa de 4/8192 a 4/16384. En C=2, k=10, dos pasos siguen fallando incluso si se permite probar también 9d. Se contaron desplazamientos circulares con máscaras y, hasta k+C=7, por recorridos completos. La cota de los pares se contrastó para todos los desplazamientos en los tamaños registrados con q²≤N.

```sh
set -eu
R=$(mktemp -d)
python3 -B control_cierre_uniforme.py --bits 4 5 6 7 8 9 10 --excesos 0 1 2 --salida "$R/votos" > "$R/cuenta"
cmp "$R/cuenta" evidencia_cierre_uniforme.txt
cmp "$R/votos" cruce_cierre_uniforme_20261217.jsonl
```

Compilar CierreUniforme con Lean 4.32.2 como en [la preparación aislada](CUATRO_INTERMEDIOS.md#reproducción).
