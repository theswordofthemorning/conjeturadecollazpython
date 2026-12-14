# Cuántas veces se puede repetir el mismo descenso

[Una familia](FAMILIA_ONCE.md) · [Cruces y primeros encuentros](OCHO_RELOJES.md) · [Calculadora](CRUCE_INTERACTIVO.html#indice) · [Lean](CadenaOnce.lean) · [Control entero](cadena_once.py)

## Una regla local para la copa

Usamos el atajo T(n)=n/2 si n es par y T(n)=(3n+1)/2 si es impar, en enteros positivos. Escribimos x∼y si sus trayectorias se reúnen con relojes independientes, incluido el cero. Para k≥0 sean x=15k+11 y Xⱼ=Rʲ(x), con R(x)=9x+2 y 1≤j≤7.

En una progresión, **los siete candidatos y el vecino x−1 llegan al mismo w tras 65 pasos**. El propio x llega a w−1. El nuevo w sigue siendo de la forma 15r+11. Esto permite que la entrada siguiente obedezca la misma regla.

    P = 2^65 = 36893488147419103232
    Q = 3^35 = 50031545098999707
    a = 28466676220907949017
    b = 38603880161019993

Un tramo es el cambio de índice k=a+Pt a r=b+Qt para un entero t≥0. Es único cuando existe. Se cumple

    w = 15r+11,              737w < x < 738w,
    T^65(x) = w−1,           T^65(x−1) = w,
    T^65(Xⱼ) = w,            T^64(15⌊k/2⌋+11) = w.

**Ejemplo mínimo.** En t=0, x=427000143313619235266 y w=579058202415299906. Las nueve entradas de reloj 65 y la entrada de reloj 64 se comprueban en el núcleo de Lean. Los pesos ajustados son 35, sumando 2j a la cuenta de salidas impares en Xⱼ. La [extensión afín](OCHO_RELOJES.md#las-tres-tablas) da toda la progresión. La cota de tamaño se obtiene comparando los términos independientes y las pendientes. Ver origen65, vecino65, base_mitad65, tramo, mitad65 y factor.

**Cómo apareció.** En la [progresión C](OCHO_RELOJES.md#un-cruce-en-147-pasos) los siete candidatos ya llegan a un mismo w en el paso 88. Se ensayó prolongar las dos posiciones consecutivas del paso 147 hasta volver a tener el sitio superior en la familia 11. Con el parámetro t de C igual a 62, seis pasos más bastan. Al tomar como nueva entrada aquel w quedan 59+6 pasos. El índice del w inicial reducido módulo 2^65 da a. Se volvieron a verificar directamente los diez caminos en a. Esto elimina la restricción ternaria que traía la elección original.

## El contador exacto

Definir para todo k≥0

    E(k) = (P−Q)k + Qa−Pb
         = 36843456602320103525 k + 23116748361171020643.

Sea ν₂(n) el número de divisiones sucesivas por dos hasta dejar un impar en n>0. Entonces

> **El número máximo de tramos consecutivos desde k es ⌊ν₂(E(k))/65⌋.**

Para un tramo, P·E(r)=Q·E(k). Como Q es impar, se pierden exactamente 65 factores dos. A la inversa, E(a) es múltiplo de P. Si P divide a E(k), entonces P divide a (P−Q)(k−a). El coeficiente es impar, luego k≡a módulo P. Puesto que 0≤a<P, se obtiene un tramo con t≥0. Por inducción existen al menos d tramos si y sólo si 2^(65d) divide a E(k). Lean certifica esta equivalencia en exacta para todo d,k≥0. E(k)>0 impide una cadena infinita desde un entero natural.

Para cada d≥1 la condición define exactamente una clase binaria porque P−Q es impar. Su residuo mínimo es

    k_d = (Pb−Qa)·(P−Q)^(−1) mod P^d,

donde el inverso se toma módulo P^d. La densidad natural en k de profundidad al menos d es 2^(−65d). La de profundidad exacta d es 2^(−65d)(1−2^(−65)). Para d=0 la última expresión se obtiene por complemento. Estos conteos se deducen por escrito de la congruencia. El valor racional que anularía E es negativo. Ningún k≥0 puede anularla.

## Qué se conserva al bajar

Para cada j del 1 al 7 se tiene en un tramo

    x ∼ Xⱼ   ⇔   w−1 ∼ w   ⇔   x ∼ 15⌊k/2⌋+11.

Es la misma pregunta para los siete j, incluso si los relojes del encuentro son distintos. Lean lo verifica en reducir65. Si r admite otro tramo hacia el índice u, entonces, escribiendo Wⱼ=Rʲ(w),

    T^65(Xⱼ)=w,        T^130(x)=T^65(Wⱼ)=15u+11.

Esto da los siete [enlaces cruzados](OCHO_RELOJES.md#la-pregunta-que-baja) al mismo r menor. En particular x∼Xⱼ equivale a w∼Wⱼ. Se puede continuar hasta la última entrada que admita un tramo. Desde ella queda una pregunta sobre los dos vecinos finales.

Por inducción fuerte, **Collatz equivale a pedir algún acierto en cada índice con 2^130 que no divide a E(k)**. Se puede omitir la clase

    k ≡ 519338092907445564696142607928592370649   (mod 2^130).

Así lo certifican enlace65 y corte65. Es una clase muy pequeña. Todavía no se sabe probar los aciertos de todos los índices restantes.

## Elegir por separado la profundidad y la espera

Dados **d≥1 y q≥3**, hay infinitos k con exactamente d tramos tales que el primer encuentro con cada Xⱼ ocurre a los **H=65d+q** pasos por ambos lados, en un mismo M>2 que llega a 1. En cada entrada intermedia con s tramos restantes el primer encuentro ocurre a 65s+q por ambos lados. Con el compañero de la mitad del índice los relojes mínimos son 65s+q y 65s+q−1. En la pareja final de vecinos son q y q. Los mínimos valen aunque se deje correr sin límite el otro reloj.

1. Los k que dan d tramos admiten una progresión k=A+Pᵈv cuyo último índice es B+Qᵈv. Esto se sigue componiendo la regla afín o anteponiendo un tramo a la vez y resolviendo una congruencia binaria con coeficiente impar. Lean usa el segundo camino en progresion.
2. Sea z=15(B+Qᵈv)+10 el menor de los vecinos finales. Si 3≤q≤65 se usa la [construcción de un primer encuentro](OCHO_RELOJES.md#cómo-se-prescribe-un-primer-encuentro) en z,z+1 con v arbitrariamente grande. Si hubiese otro tramo los vecinos seguirían separados a los 65 pasos, imposible después de reunirse con relojes iguales.
3. Si q>65 se fija primero z=4⁴m+1, posible porque la pendiente de z es impar. En ocho pasos quedan 3⁴m+1 y 3⁴m+2, con pendiente 15·3^(35d+4) en el nuevo parámetro. Se prescribe ahora q−8. El sitio superior z+1 es 2 módulo 256, mientras que 15a+11 es 194 módulo 256. El último índice no admite otro tramo.
4. La construcción deja dos predecesores distintos justo antes de M y certifica su llegada a 1. Recorrer hacia atrás los d intercambios de vecinos conserva la separación del último paso. La imposibilidad de visitar M dos veces excluye cualquier reunión anticipada, también con relojes independientes.

En [CadenaOnce.lean](CadenaOnce.lean), elegir_fin excluye el tramo adicional, forzar permite imponer una cota inferior arbitraria a k, final_cadena y siete_cadena se aplican a cada sufijo, y mitad_cadena da los dos relojes con la mitad. La existencia conjunta es para una selección infinita de representantes. Las fórmulas de 65 pasos y el contador sí son válidos para todos los índices de sus respectivos dominios.

## Una consecuencia para la densidad

Con la [notación de los ensayos equilibrados](OCHO_RELOJES.md#cuánto-añade-el-cruce), sea D₂ la clase de al menos dos tramos. Para h≥129 se tiene exactamente

    δ(¬Vₕ ∩ ¬Pₕ ∩ D₂) = 2^(−130) F(h−129).

En efecto, en el instante 130 para x y los siete Xⱼ, y 129 para la mitad del índice, el origen queda en un vecino y los otros ocho en el otro. Los pesos ajustados valen 70 y la pendiente del vecino inferior en el parámetro libre es 15·3^70. El fallo de Vₕ implica el fallo de la comparación paralela de x con la mitad. Sin embargo el cruce con el índice tras el primer tramo ya está disponible. Esta cota para el traslado después de los dos ensayos mejora el factor 2^(−147) a 2^(−130) a costa de cambiar el argumento de F. No se suman las dos cotas. Se trata de una deducción escrita para el ensayo paralelo Pₕ.

## Verificación y límite

Ejecutar `sh comprobar_ocho.sh` en este directorio. El [guion](comprobar_ocho.sh) compila con Lean 4.32.2 y repite el [control independiente](cadena_once.py) de [49 ejemplos](evidencia_cadena_once.txt) hasta 64 tramos. Incluye q=3, 4, 10, 11, 65, 66 y 127. En d=64 y q=127 hay un primer encuentro en 4287 pasos y otros 18 074 desde M a 1. Los ejemplos se eligen por congruencias binarias y se verifican por órbitas con enteros. La prueba general elige M mediante potencias de 16.

La divisibilidad detecta todos los tramos **de esta regla**. El resto 2 módulo 8 de sus entradas excluye los [imitadores de los tres ciclos negativos](FUEGO_ONCE.md) desde tres pasos de imitación. Hay que estudiar esas clases por separado.
