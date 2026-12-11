# Vicuñas. El encuentro triangular sí puede adelantarse al descenso

Con el atajo positivo T tomamos X≥1 y m=9X+d, d=±1. Un encuentro **libre** admite cualquier par de instantes entre cero y t. En un encuentro **equilibrado** las posiciones coinciden al mismo tiempo y el contador impar de X alcanza el de m más dos. El descenso real es la primera visita estrictamente por debajo de m. Los plazos se miden desde el arranque de ambos enteros.

| Familia | Sin adelantos libres en ningún entero | Clase entera con encuentro equilibrado | Primer descenso del menor representante de esa clase |
|---|---:|---:|---:|
| m=9X+1 | t=0,…,37 | t=122 | t=167 |
| m=9X−1 | t=0,…,37 | t=330 | t=333 |

A t=37 quedan 967378591 clases entre las 2³⁷ de cada familia tras el descenso. El cotejo incluyó coincidencias con relojes distintos y enteros aislados. Los extremos 122 y 330 son cotas superiores para el primer adelanto global; su minimalidad global sigue abierta. [Censo por clases y bordes](censar_tachadores.cpp) · [Evidencia](evidencia_adelanto.txt).

## Dos certificados que se pueden leer directamente en enteros

En el signo + el representante es m=21721318853294935909586588895675482095, X=2413479872588326212176287655075053566. A los 122 pasos ambos están en 67094139589595429438233206638929904831. En m se han dado 78 pasos impares y en X se han dado 80. Cada valor anterior de m tras el arranque es superior a m. La tabla de evidencia conserva también los valores del signo −. Allí los contadores finales son 209 y 211. Para los dos representantes, el primer encuentro libre ocurre en el instante indicado.

Si m₀ y X₀ son esos representantes y L es el plazo, todas las parejas

    (X₀+2ᴸq, m₀+9·2ᴸq), q≥0 entero,

tienen el encuentro y siguen sin descenso. En efecto, en el paso i el incremento al trasladar la semilla binaria por 2ᴸq es 2ᴸ⁻ⁱ3ˢq, con el factor 9 adicional para la trayectoria de m. Los dos incrementos son iguales al final; en cada prefijo de m se verificó 3ˢ≥2ⁱ. El [certificado Lean](VicunasAdelanto.lean) evalúa las dos rectas en aritmética natural y prueba el enunciado para todo q. El [contraste físico](verificar_adelanto.py) cuenta también los impares, las parejas de instantes libres y el primer descenso de cada representante.

## Localización y efecto para todos los plazos posteriores

La [búsqueda reproducible](buscar_adelanto.py) usa el estado afín (g,D) de una pareja, con g igual al contador de m menos el de X, incluida la ventaja inicial de dos. Si g≥0 se escribe m=3ᵍX+D en las coordenadas del paso; para g<0 se intercambian los papeles. Un siguiente bit de paridad de m determina el de X y el estado hijo. Para cada camino consideramos la reserva multiplicativa necesaria al inicio para que el producto 3ˢ/2ⁱ nunca quede por debajo de uno. En la caja |g|≤10, |D|≤25000, la reserva mínima para poder fusionarse en a lo sumo j pasos satisface

    R₀(0,0)=1; R₀(e)=∞ en otro estado.
    Rⱼ₊₁(e)=max(1, min(2Rⱼ(hijo par), (2/3)Rⱼ(hijo impar))).

La fusión conserva valor uno. Salir de la caja cuesta infinito. Todo valor finito es uno o un racional 2ᵏ/3ˢ con k≤j; el programa los ordena exactamente y reconstruye las decisiones. Dio 122 y 330 como primeros plazos **dentro de esa caja y bajo el requisito del producto en cada prefijo**. Lean verifica las clases sin usar el método que las encontró.

Escriba Dₜ para el número de palabras de t paridades con 3ˢʲ≥2ʲ en cada prefijo. A cada palabra certificada de longitud L se le pueden añadir **todas las Dₜ₋ᴸ continuaciones** con esa propiedad. El producto se multiplica y el encuentro persiste. Los bits futuros de m recorren todas las palabras una vez por bloque porque el multiplicador al levantar la coordenada es impar. Así, para todo t≥L, hay al menos Dₜ₋ᴸ clases binarias adicionales por encuentro en ese signo. Como Dₜ≤2ᴸDₜ₋ᴸ, representan al menos 2⁻ᴸ de las clases que sobreviven al descenso multiplicativo. Para cada plazo fijo los posibles bordes individuales del descenso real tienen densidad cero. Al pedir una continuación larga de impares el adelanto en pasos sobre el descenso real se hace arbitrariamente grande entre enteros positivos.

En el signo + la ganancia persiste al añadir cualquier tope finito b de predecesoras menores de pendiente directa >1. Para m≡1 mod 3^max(2,b) esas palabras son imposibles: una congruencia compatible para s≤b daría al sustituir m=1 un antepasado entero a=(2ʲ−B)/3ˢ<1 cuya palabra lleva a 1. Todo entero no positivo permanece no positivo. Por el teorema chino de los restos se cruza la condición ternaria con cada palabra triangular ganadora. El [cálculo de las predecesoras](LIMITES_PREDECESORAS.md) prueba una fracción protegida mucho mayor. En el signo −, 6X−1 ya es un antepasado menor de un paso para cada m.

## Reproducción

Desde esta carpeta se pueden repetir los conteos con estos mandatos. La búsqueda en la caja usa NumPy. La compilación de Lean requiere mathlib en el entorno de Lean 4.32.2 del laboratorio.

```sh
c++ -O3 -std=c++17 censar_tachadores.cpp -o /tmp/censo_vicunas
/tmp/censo_vicunas 37
python3 -B verificar_adelanto.py --plazo-palabras 330
python3 -B buscar_adelanto.py --plazo 330 --nivel 10 --radio 25000
python3 -B cola_predecesoras.py --impares 16 --corte 128 --fin 512
lean VicunasAdelanto.lean
```
