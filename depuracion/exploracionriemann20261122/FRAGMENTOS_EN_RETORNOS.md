# Perdices. Cuántos patrones periódicos exige una vuelta precisa

Murmuration Collatz y Aaron Kyle Solomon estudian vueltas que terminan a distancia ≤x^{1−ε} del valor inicial x. Su teorema 1(b) localiza un impar bajo cuando la duración es x^{o(1)}. El teorema 2 estudia cuántos fragmentos de un diccionario periódico fijo hacen falta para describir la vuelta, sin restringir su duración. En los [retornos que acabamos de forzar](RELOJ_RETORNOS_PRECISOS.md) se puede contar esos fragmentos directamente usando la inyectividad y el máximo de la órbita. [Preprint 147, §§3–4](https://rstation.ai/problems/collatz/papers/147).

## Cuenta para cualquier tramo inyectivo

Sea w la palabra de paridades de h pasos y U el máximo de los h+1 estados distintos. Tome k≥2 con 2ᵏ>U y suponga h≥k. Fije un diccionario finito de periodos binarios no vacíos y llame P a la suma de sus longitudes. Un fragmento puede empezar en cualquier fase y tener cualquier longitud positiva dentro de la repetición de un periodo. Si se pueden concatenar b fragmentos para escribir w,

    h−k+1 ≤ P + (b−1)(k−1).

Las h−k+1 ventanas de k paridades son distintas porque sus semillas son distintas y menores que 2ᵏ. Las ventanas contenidas en un fragmento pertenecen a un catálogo de a lo sumo P palabras distintas, una por fase de cada periodo. Las restantes atraviesan alguna de las b−1 fronteras. Cada frontera puede estar dentro de a lo sumo k−1 ventanas. Si w no admite descripción, se le asigna coste infinito como en el preprint.

En los bloques del teorema del reloj tome k=⌈log₂(U+1)⌉, ahora con U el máximo del bloque entero. Entonces k=O(log Q), y h≥Q para las entradas típicas. Para cada diccionario fijo sus vueltas precisas exigen Ω(h/log Q) fragmentos, en particular Ω(Q/log Q). El mismo cálculo se aplica a cada una de las r+1 ventanas desplazadas, que tienen la misma duración y siguen siendo inyectivas. La deducción utiliza la cota de altura especial de estos bloques. No mejora el teorema externo para trayectorias arbitrarias.

## Una trayectoria comprobable

Con semilla 15811, las fechas 1 y 85 son dos entradas desde abajo en [19683,59049). Los valores de entrada son 23717 y 23813. Difieren en 96, comparten su resto módulo 16 y cumplen la tolerancia relativa 1/76 del reloj Q=19. La espera es 84 pasos.

| Pasos tras la entrada | Primera visita | Segunda visita | Diferencia |
|---:|---:|---:|---:|
| 0 | 23717 | 23813 | 96 |
| 1 | 35576 | 35720 | 144 |
| 2 | 17788 | 17860 | 72 |
| 3 | 8894 | 8930 | 36 |
| 4 | 4447 | 4465 | 18 |

En el primer paso la diferencia absoluta sube, y la diferencia relativa sigue dentro de la tolerancia. Se midió además el coste mínimo exacto de la palabra de 84 pasos para el diccionario fijo {0, 1, 10, 110}. Una programación dinámica sobre todas las fases y longitudes obtiene **24 fragmentos**. Es un ejemplo finito de las dos propiedades. Los límites se demuestran por separado.

También hay excepciones reales al plazo inferior. En el reloj Q=84, la semilla 4617 llega a 4616 en sólo 46 pasos y pasa por el impar 103 en el paso 15. Es el mismo destino del [ejemplo de las cuatro llegadas](LLEGADAS_COMUNES.md). La aparición de 4617 entre las semillas que visitan su predecesor es conocida. [OEIS A070991](https://oeis.org/A070991).

Lean coteja los dos instantes, los extremos desplazados, la tolerancia inicial y la contracción relativa general. El conteo de fragmentos y la selección de las fechas típicas tienen prueba escrita. El coste del ejemplo se calculó en Python. [Verificador y ejemplos](cotejar_reloj_retornos.py) · [Evidencia](evidencia_reloj_retornos.txt).
