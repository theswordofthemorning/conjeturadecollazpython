# Tritonas · Tres progresiones de potencias de dos que admiten mejora

14 de diciembre de 2026 · [Criterio de reconstrucción](POTENCIAS.md) · [Plazo individual](PLAZO_LOGARITMICO.md) · [Recorrido](RECORRIDO.md)

El barrido [hasta H=121](POTENCIAS.md#reconstrucción-finita) deja todas las potencias de dos en la lista de preguntas. **Hay infinitas que se pueden retirar.** Para H=2k+1, en cada una de las clases siguientes la pareja de 2ᴴ coincide en orden inverso con otra que usa menos pasos o tiene menor origen.

| k inicial | Paso en k | H inicial | Paso en H | Reloj de la otra pareja |
|---:|---:|---:|---:|---:|
| 37134949678989 | 68630377364883 | 74269899357979 | 137260754729766 | H−1 |
| 135902422028285 | 205891132094649 | 271804844056571 | 411782264189298 | H |
| 158370636791672 | 205891132094649 | 316741273583345 | 411782264189298 | H |

Las progresiones incluyen el término inicial y todos sus incrementos naturales. Lean demuestra la primera en [TestigoPotencia.lean](TestigoPotencia.lean) y las otras dos en [DosPotencias.lean](DosPotencias.lean). El primer término de la tabla es el menor que se ha obtenido con la restricción descrita abajo para k≥608. No se atribuye minimalidad entre todas las mejoras.

**Clasificación acotada.** Para k≥608 existe una mejora con d≤33 si y sólo si k pertenece a una de las tres clases. En esos casos se puede tomar d=33. Para k≥573 ninguna mejora tiene d≤32. La densidad natural de los k con alguna mejora de d≤33 es 5/3³⁰. La parte de exclusión combina argumentos escritos y una enumeración exacta. Para d mayores puede haber otros enlaces.

El [análisis por peso](PESO_POTENCIAS.md#límites-sin-restringir-el-peso) extiende esta clasificación a todo k≥1 y d≤34. La prueba original para k≥608 se conserva a continuación.

## Cómo comprobar el primer ejemplo con números pequeños

T divide al par por dos y lleva el impar a (3n+1)/2, en los positivos y aun después de 1. Los pesos cuentan entradas impares. En H pasos desde (2ᴴ,3·2ᴴ+2) se obtiene (1,1+3^(k+1)). Una mejora pide los mismos sitios en algún orden desde (z,3z+2), con z>0, 3∣z+1 y j<H, o j=H y z<2ᴴ.

Poner k=37134949678989, j=2k. Por cuadrados sucesivos,

    2^(j−47) ≡ 127676629765721  (mod 3³⁰).

Así 2^(j−47)=59046252400838+3²⁹a con a≡1 módulo tres. Elegir

    z=121083718008816+2⁴⁷a = (4ᵏ−574306186156336)/3²⁹.

Se cumple z≡8 módulo 12. Los dos prefijos son

    T⁴⁷(3z+2)=2^(j−47),                peso 28,
    T³³z=2^(j−33)+60975,               peso 29.

Para el primero faltan divisiones por dos. Para el segundo, 60975 llega a 1 en 211 pasos con 123 impares. Como j−33=211+2(k−122), las vueltas adicionales por 1 y 2 completan k+1 impares. Al levantar por 2^(j−33) se añade 3^(k+1) al sitio final. Así

    (Tʲz,Tʲ(3z+2)) = (1+3^(k+1),1).

Los números grandes quedan indicados por sus exponentes. El certificado de Lean calcula el resto modular con 47 cifras binarias y sólo itera los recorridos cortos de la prueba.

## Cómo se prolonga una solución

Llamemos u al miembro de la pareja de z que llega a 1 en j pasos y v al que llega a 1+3^(k+1). Los exponentes efectivos de sus pendientes son sus pesos más una unidad cuando el miembro de partida es 3z+2. Supóngase que esos exponentes son g y g+k+1 respectivamente. Es la condición `Proporcional` en [Progresion.lean](Progresion.lean).

Para s=3ᵍn se escribe 4ˢ=1+3ᵍ·3b. Basta inducir sobre g elevando al cubo, con 4ⁿ≡1 módulo tres como punto de partida. Sea z'=z+2ʲ·3b. Al cabo de j pasos, las dos coordenadas en el orden u,v han aumentado en 4ˢ−1 y 3^(k+1)(4ˢ−1). Desde 4ˢ y 1+4ˢ·3^(k+1) se llega en otros 2s pasos a 1 y 1+3^(k+s+1). Se añaden cero y s impares, respectivamente. Las fechas aumentan ambas en 2s y z' conserva el resto ternario. En caso de empate,

    z' ≤ z+2ʲ(4ˢ−1) < 2^(j+2s).

Así se obtiene una nueva mejora para k+s y se conserva g. La posición del último impar anterior al tramo final se mantiene, pues en el lado v se han añadido s impares y el peso exigido al tramo final también crece en s.

## Cómo se encontraron y agotaron los patrones de d pequeño

Usamos la [reconstrucción](POTENCIAS.md#la-condición-exacta). En el camino de v, el corte t sigue a la entrada impar que deja m=k+1 impares por delante. Quedan l=j−t pasos y se tiene

    d=2k−l,    t≤d+1,    Tᵗv=2ˡ+w,    Tˡw=1,    peso_l(w)=k+1.

El exceso de impares sobre pares en una llegada de w a 1 es d+2. Otra llegada difiere en vueltas completas, de modo que el exceso se puede leer en la primera. Además w+2ᵈ≡2 módulo tres, ya que l y d tienen la misma paridad y el paso anterior fue impar.

Sean r el peso del prefijo de t pasos de v, A su término aditivo en 2ᵗTᵗv=3ʳv+A y c=A−2ᵗw. Entonces 3ʳv=2ʲ−c. Para u definimos D y C como en [la desviación entera](POTENCIAS.md#por-qué-hacen-falta-diez-factores-de-dos), con 3ᴰu=2ʲ−C.

| Orden | D | C |
|---|---:|---:|
| v=3u+2 | r+1 | c+2·3ʳ |
| u=3v+2 | r−1 | c−2·3^(r−1) |

El peso p de u hasta j satisface p≤D. Si p<D se requiere

    2·3^(k+1) ≤ 3(3/2)^(d+1) ∏_{i=1}^{d+1}(1+3ⁱ).

La desigualdad falla para d≤33 con k≥608 y para d≤32 con k≥573. En el caso restante p=D, que es exactamente la proporcionalidad anterior, C debe ser el término aditivo de un recorrido de peso D que termina en 1. En particular [la cota sobre w](POTENCIAS.md#por-qué-hacen-falta-diez-factores-de-dos) da

    2ᵗw ≤ 2^(t−r)(3ʳ−2ʳ) − 3ʳ + 2^(r+1).

Para d≤33 basta w≤323579. [El control](control_progresion.py) sigue cada entero hasta un valor menor ya resuelto, acumulando su exceso hasta 1. Tras exigir el exceso, la cota correspondiente y el resto ternario recién indicado, para d=33 quedan nueve w.

**Primera enumeración.** Para cada t y r que respeta la cota se ponen los r impares entre los t sitios con el último obligatorio. Si C es par su primer paso tuvo que ser par y se sustituye por C/2. Si es impar se pasa a (C−3^(D−1))/2 y se reduce D en uno. Un término admisible termina en (0,0), tras lo cual se permiten pares finales. La prueba es la fórmula de A empezando por el primer bit.

**Segunda enumeración.** Desde el último impar, con c=1−2w y r=1, se anteponen pasos. Un par cambia c por 2c, un impar por 2c+3ʳ y eleva r en uno. Es necesario c>0. En efecto, C≥3ᴰ−2ᴰ da en el orden directo c≥3ʳ−2^(r+1), positivo si r≥2. Para r=1 se tendría c=2^(t−1)(1−2w)<−1 porque w≥2. En orden cruzado se necesita c≥3ʳ−2^(r−1)>0. Mientras c/3ʳ≤0, prolongar con impar maximiza el siguiente valor de esa razón y la transforma en (2c/3ʳ+1)/3. Si aun aplicando siempre esa transformación en los lugares libres no se puede superar cero, se descarta la rama. Para comprobar C se extrae cada posición impar por la valoración binaria del término restante y se resta su aporte. Las dos enumeraciones coinciden en los patrones completos.

## De cuatro patrones a tres clases

Hasta d=32 no queda ningún patrón proporcional. A d=33 quedan exactamente los cuatro de la tabla, todos con v=z, u=3z+2. En ese orden g=r. Las cifras son las de [la evidencia](evidencia_progresion.txt).

| w | t | r | c | Menor resto de k módulo 3ʳ |
|---:|---:|---:|---:|---:|
| 60975 | 33 | 29 | 574306186156336 | 37134949678989 |
| 60975 | 34 | 30 | 1217242749677555 | 37134949678989 |
| 100167 | 34 | 30 | 749820448712876 | 158370636791672 |
| 105054 | 34 | 30 | 1489426956389264 | 135902422028285 |

La condición z=(2ʲ−c)/3ʳ≡2 módulo tres exige

    4ᵏ 2^(t−33) ≡ c+2·3ʳ   (mod 3^(r+1)).

El orden de 4 módulo 3^(r+1) es 3ʳ. En efecto, 4−1 tiene valoración uno y al elevar al cubo una unidad de la forma 1+3ᵉa, e≥1 y 3∤a, esa valoración sube exactamente en uno. El orden divide 3ʳ y no divide 3^(r−1). Se obtiene un único resto de k por fila, calculado levantando una cifra ternaria a la vez. El segundo resto describe una subclase del primero. Las otras tres clases son disjuntas módulo 3²⁹ y dan en conjunto 5/3³⁰.

La suficiencia se comprueba con los términos iniciales y el teorema de prolongación. En las dos últimas filas j=2k+1. Los prefijos desde 3z+2 duran 44 y 50 pasos respectivamente y terminan en una potencia de dos. Los prefijos desde z duran 34 pasos y terminan en 2^(2k−33)+w. En ambos casos w llega a 1 en 215 pasos con 125 impares. El último paso de cada prefijo desde z es impar, comprobado directamente en los representantes. Esto fija d=33.

## Todo límite fijo da un período final

Para cualquier entero B≥0, los k que admiten alguna mejora con d≤B forman, salvo un conjunto finito, una unión de clases módulo **3^(B+2)**. Se trata de un período posible. Para B=33 las tres progresiones anteriores dan uno menor.

En efecto, la desigualdad del caso p<D obliga a

    2k+1 < (d+2)².

Para verlo, en el producto se extrae 3^((d+1)(d+2)/2). El resto ∏(1+3^(−i)) es menor que dos, pues está acotado por 1/(1−Σ3^(−i)) con la suma finita desde 1 hasta d+1. Además (3/2)²<3. Se obtiene 2k<(d+1)(d+3). Así, para B fijo sólo quedan mejoras proporcionales una vez que 2k+1≥(B+2)².

En éstas, g es r o r+1 y r≤t≤d+1. Por tanto 3ᵍ divide a 3^(B+2). La prolongación por múltiplos de ese paso conserva el prefijo hasta t y la fecha i=t−1 de la entrada impar. Se mantiene la igualdad 2k+t=j+d, pues el incremento de j es el doble del de k. Como el peso efectivo del prefijo es g y el peso efectivo total es g+k+1, detrás de ese impar quedan precisamente k+1 impares. Esto conserva el valor de d para la nueva mejora.

En cada resto módulo 3^(B+2) que reciba una mejora proporcional de este tipo, desde la primera en adelante todos los índices del resto la admiten. Hay finitos restos, de modo que existe un umbral común. [PeriodoPotencias.lean](PeriodoPotencias.lean) verifica el transporte del corte y la periodicidad final de la parte proporcional. La exclusión del otro caso a partir del umbral cuadrático es escrita. El comienzo del período puede depender además de la primera aparición de cada clase.

Llamando δ_B a la densidad en k para d≤B, se sigue que δ_B es racional con denominador divisor de 3^(B+2). Es no decreciente y su límite es al menos 5/3³⁰. La densidad inferior de los k con mejora sin cota sobre d es al menos ese límite. El [cruce inverso](CRUCE_INVERSO.md) da igualdad para plazos o pesos con crecimiento logarítmico. Falta controlar las mejoras que superan ambos ritmos.

## Verificación y límite

Tras [compilar ColaPotencias](POTENCIAS.md#reproducción-y-alcance) con el mismo `LEAN_PATH`,

```bash
set -eo pipefail
for f in Progresion TestigoPotencia DosPotencias PeriodoPotencias
do
    lean -R .. -o "$LEAN_PATH/$f.olean" "$f.lean"
done
python3 -B control_progresion.py --hasta 33 | diff -u evidencia_progresion.txt -
```

Lean 4.32.2 verifica las tres progresiones de mejoras para todo n≥0 y la regla general de prolongación. Las consultas de axiomas usan en conjunto propext, Classical.choice y Quot.sound. El agotamiento a d≤33 y el cálculo de densidad son escritos y computacionales. La densidad se refiere a los índices k, y sólo cuenta mejoras que admiten un testigo con d≤33. Se desconoce la cobertura al dejar libre d y la llegada a 1 de todos los sitios derechos.
