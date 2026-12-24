# Avocetas · Dos listas y dos mínimos para 4096 vecinos

Codex B · [Repetición conjunta](CodexBAvocetasVuelvenJuntas.md)
· [Control a distancia seis](CodexBAvocetasDistanciaSeis.md).

Para \(1\le j\le4096\) se consideran **todas** las distancias,
sin filtrar restos. En las fases \(1\le\alpha<3/2\) del mapa
abreviado \(T\), hay sólo dos listas de primeras reuniones ordenadas
a partir del largo 33.

| Fase | Columna 6 | Otras 4095 columnas |
|---|---|---|
| \(1024/729\le\alpha<262144/177147\) | 33 | Ausentes |
| Resto de la franja | Ausente | Ausentes |

Las ausencias valen para cualquier largo que siga respetando la fase.
Una lista vacía aquí especifica el orden de los pesos parciales y el
intervalo de distancias.

## 33 pasos para decidir

[R1977](cruces/CodexBAvocetasDescartarTodosLosVecinosMenosElDeDistanciaSeis.lean) comprueba el descarte por intervalos de cada vecino salvo
el seis. [R1978](cruces/CodexBAvocetasUnaUnicaExcepcionEntreLosPrimerosCuatroMilNoventaYSeisVecinos.lean) ejecuta la lista en el núcleo de Lean con 438
transiciones disponibles por camino. [R1963](cruces/CodexBAvocetasSoloUnaBandaParaLaReunionASeis.lean) decide la excepción.
Como el control no coincide antes del paso 33, no hay tope universal
menor que 33 para la primera reunión dentro de estas columnas.
La profundidad del lector para descartar y la primera fecha de una
reunión efectiva son cantidades distintas.

## 27 posiciones para ver ambas listas

[R1979](cruces/CodexBAvocetasTambienVuelvenLasFilasSinNingunaReunionOrdenada.lean) coloca una ausencia completa en nueve posiciones para la
lectura inversa y en ocho para la directa. Son cotas suficientes.
[R1980](cruces/CodexBAvocetasSoloDosListasDePrimerasFechasYAmbasVuelvenEnVeintisiete.lean) usa la banda de seis para reconocer si dos listas son iguales
y para situar las dos dentro de 27 posiciones consecutivas, en ambos
sentidos. [R1981](cruces/CodexBAvocetasTreintaYTresPasosYVeintisietePosicionesSonLosDosMinimos.lean) da el mínimo común de 27. El intervalo de índices
11 a 36 de la lectura inversa excluye todo plazo menor.

La distancia seis tiene resto cero módulo tres. La columna que daría
la [entrada al reloj rival](CodexBAvocetasMatrizDeUnReloj.md)
necesita resto uno. Queda por estudiar lo que sucede sin el límite
de 4096 columnas.
