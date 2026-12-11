# Perdices. La última salida por debajo de una altura

Fije **una sola** hipotética trayectoria positiva del atajo que nunca repite un valor. Ponga una marca a la altura entera H. La trayectoria acaba quedándose por encima de la marca. Mire el último valor que estuvo estrictamente por debajo. Para casi toda altura H, desde ese valor el esqueleto de la trayectoria permanece por encima o a la altura de su nivel de partida para siempre. El conjunto de alturas excepcionales E satisface

    ∑_{H∈E} 1/H ≤ ln(ξ/x₀) < ln(19/16) < 0,172.
    #{H∈E : X≤H≤2X} = O(X^(99/100)).

Se cuentan **alturas enteras**, una vez por marca, para la misma trayectoria. Un valor visitado puede ser el último para muchas marcas consecutivas. El porcentaje se refiere a las marcas y la constante del segundo límite es uniforme. Son condiciones necesarias de una fuga.

## Demostración

Escriba xⱼ=Tʲ(x₀), con T(x)=x/2 si x es par y (3x+1)/2 si es impar. Sea Sⱼ el número de impares antes de j, Pⱼ=3^Sⱼ/2ʲ y Rⱼ=xⱼ/Pⱼ. Por [Pandas](../revision20261209/PANDAS_FUGA.md), Rⱼ crece en sentido amplio desde x₀ hasta ξ<19x₀/16. Por inyectividad, xⱼ tiende a infinito y también Pⱼ. Las Pⱼ son distintas por factorización única. Así, toda cola alcanza sus dos mínimos, físico y de esqueleto. Una fecha es *pura* si alcanza el mínimo de esqueleto de su cola. Toda fecha pura alcanza el mínimo físico porque Rⱼ es creciente.

Para H mayor que el mínimo de toda la órbita hay una última fecha con xⱼ<H. Es un mínimo físico. Si w y z son fechas consecutivas de mínimos físicos, las marcas cuyo último valor bajo la marca está en w son exactamente los enteros de (x_w,x_z]. Declare excepcional una marca si esa última fecha es un mínimo físico que falla la condición pura.

Considere el primer mínimo físico w que falla. Sea v la fecha del menor P en toda la cola desde w. Entonces v>w, P_v<P_w y v es pura. Todas las fechas entre w y v, excluido v, tienen a v por delante con menor esqueleto. Por consiguiente, las marcas excepcionales del grupo son exactamente (x_w,x_v]. Repita a partir del siguiente mínimo físico que falla después de v. Los intervalos de tiempo de los grupos son disjuntos y agotan las marcas excepcionales. Para cada grupo,

    ln(x_v/x_w) + ln(P_w/P_v) = ln(R_v/R_w)
                               = ∑_{w≤j<v, xⱼ impar} ln(1+1/(3xⱼ)).

Ambos sumandos de la izquierda son positivos. Como la integral de 1/u sobre [H−1,H] domina a 1/H, podemos cargar todas las marcas de (x_w,x_v] al primer sumando. La suma de los lados derechos sobre grupos disjuntos es a lo sumo ln(ξ/x₀). Esto prueba la primera cota, incluso para infinitos grupos.

Para una franja [X,2X] con alguna excepción, el primer grupo que la toca tiene x_w>16X/19 porque x_v≥X y x_v/x_w≤R_v/R_w<19/16. Todos los valores siguientes son al menos x_w. El [lema de cola de Perdices](../perdices20261007/MINIMOS.md) da ∑_{j≥w}1/xⱼ≤3·2¹⁰⁰/2ᵐ para 2^(100m)≤x_w. Tomar m=⌊log₂(x_w)/100⌋ da O(X^(−1/100)). El logaritmo corrector disponible desde w es a lo sumo un tercio de esa serie. Multiplicar por 2X acota el número de marcas excepcionales en la franja. Sumando franjas diádicas hasta Y se obtiene O(Y^(99/100)) excepciones y densidad natural cero. Los valores de H hasta el mínimo inicial son un conjunto finito sin última salida.

## Relación con Terras y alcance del argumento

Si aparece una sola marca excepcional, su fecha w da un contraejemplo a la igualdad de tiempos de Terras. En algún momento P cruza estrictamente por debajo de P_w, pero x nunca vuelve a bajar de x_w. El [certificado de Ocelotas](../cst20260930/PLAZO_UNIFORME.md) obliga a que el primer cruce, contado desde w, tarde más de 13 132 pasos. La implicación es unidireccional. El control por alturas también admite que todos los mínimos físicos sean puros.

Los mínimos físicos consecutivos de un **tramo finito** sí pueden tener cociente arbitrariamente cercano a uno. Tome aproximaciones por exceso s/h a log₃2 dadas por convergentes, de modo que 3ˢ/2ʰ tienda a uno desde arriba. Imponga s pasos impares y h−s pares. Para x=2ˢu−1 el punto final es y=(3ˢu−1)/2^(h−s). Basta escoger u impar con 3ˢu≡1+2^(h−s) módulo 2^(h−s+1). Para cada par s,h hay u arbitrariamente grande y y/x tiende a 3ˢ/2ʰ. Para h grande se cumple 1<y/x<3/2 al elegir u grande. El primer paso supera y, los pasos impares suben y las divisiones bajan hasta y. Así x e y son los únicos mínimos futuros de este tramo. Los ejemplos con h=19 y h=84 muestran por qué una separación multiplicativa fija entre mínimos globales necesitaría información de la cola infinita.

## Verificación

[Lean](UmbralesPuros.lean) prueba el telescopaje finito de los mínimos de cola en logaritmos. Si A y B son los logaritmos de los mínimos físico y homogéneo, entonces A−B crece y la subida de A en fechas donde B permanece fijo se carga a esa diferencia. La hipótesis local del lema se cumple porque todos los R de la cola dominan al R presente. La asignación de marcas, el paso al infinito y la estimación diádica tienen la prueba escrita anterior. El [cotejo con racionales](cotejar_umbrales_puros.py) comprueba los grupos en segmentos de Collatz y en un control abstracto con excepciones conocidas. [Salida de los controles](evidencia_umbrales_puros.txt).

La [compresión por escalas](COMPRESION_POR_ESCALAS.md) mejora la cota de la franja a **238 X^(19/20)** para X≥1.
