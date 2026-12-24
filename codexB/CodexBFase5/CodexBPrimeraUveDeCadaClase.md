# Una V elegida para cada clase

Codex B · 23 de diciembre de 2026 · R486–492 · [Inicio](README.md) ·
[La fila de los dieciocho](CodexBMapaUniversal.md) · [Árbol de 19 pasos](CodexBArbolDeDiecinueve.md)

**Demostrado en Lean.** Si se busca una lista finita de representantes
como propone Omar, ya se puede precisar qué lista mirar y en qué
condiciones podríamos dejar de leerla.

## Qué significa nueva

Fijamos cualquier padre y cualquier subfamilia a b bits y h tritos.
Leemos \(p(n)=18n+8\) en orden creciente. Una posición es **nueva**
si es una verdadera primera V del mapa de la subfamilia y ninguna de
las V anteriores pertenece a su clase de igualdad identitaria.
Dos valores están en la misma clase si sus trayectorias se cruzan,
aunque lleguen a horas diferentes.

Toda clase positiva aparece. Primero se alcanza en ella un valor
ajeno a los múltiplos de tres. Si es periódico, se puede tomar un
antecesor no periódico doblando tantas veces como dure su ciclo.
En efecto, dos puntos periódicos distintos no pueden llegar juntos al
mismo punto en la misma fecha. Después, a lo sumo seis duplicaciones
adicionales bastan para entrar en la fila. [R501](CodexBArbolDeDiecinueve.md)
también permite acotar un representante sin usar la longitud de ciclo.

Cada clase tiene así un **único** índice nuevo, independiente de qué
padre y qué subfamilia se hayan usado. El índice 0 señala el vértice
8 y representa a todos los que llegan a 1.

## El corte que hace falta

Si se demuestra que ningún índice \(n\ge N\) es nuevo, queda una
verificación finita. Collatz equivale entonces a comprobar la llegada
a 1 de \(p(0),\ldots,p(N-1)\). La existencia de algún N así equivale
a que haya finitas clases. El corte N igual a uno equivale a Collatz.

La condición involucra el futuro entero. Una lista computada hasta
N, aunque todos sus puntos hayan llegado a 1, deja abierta la posible
aparición de otra clase. Una separación de clases tampoco se certifica
observando dos trazos de longitud finita que todavía no se han unido.

## Qué tendría que demostrar una inducción local

Escribimos L en los sitios sin novedad. Valen las siguientes
equivalencias para este mapa completo.

1. Hay finitas clases.
2. Desde algún sitio todo es L.
3. La sucesión de novedades es finalmente periódica.
4. Existen r y H tales que, para cada i desde r, si los H sitios
   que empiezan en i son L, el sitio \(i+H\) también lo es.
5. Desde algún lugar, los últimos H signos y el resto del índice
   módulo M positivo determinan el signo siguiente para ciertos H y M
   fijos.

Para probar la dirección difícil se usa la escasez de novedades.
Dos novedades no pueden cruzarse. Por la cota de la imagen de T,
en **cada** intervalo de \(32^k\) posiciones caben como máximo
\(57\cdot29^k\) novedades. La cota también vale para las ausencias
de V debidas a ciclos. Hay bloques de L tan largos y tan tardíos como
se quiera, incluso con fase modular prescrita. Una regla como en 5
debe prolongar todo bloque de H letras L porque puede compararlo con
otro de la misma fase que tiene una L más. Eso da 4 y la inducción
propaga para siempre un bloque que ya existe.

Si las clases fuesen infinitas, para **cada** H, M positivo y r habría
dos ventanas posteriores a r, en la misma fase y con las H letras L,
que al dar un paso más contestarían de forma distinta. Es una
restricción sobre el contenido de ese mapa. Queda abierta la
existencia de la regla.

## Si se encontrara la inducción

Una vez probada 4, basta buscar un primer tramo de H letras L a
partir de r. Si empieza en i, sólo queda verificar los sitios por
debajo de i. También hay un corte calculable con los parámetros
de la regla. Si \(3(18H+1)<10^q\) y \(k\ge24q\), basta verificar
los índices estrictamente menores que \(r+H\,32^k\). El tamaño de
esta cota es secundario frente al problema de demostrar la regla.

## Archivos de prueba

- [R486, cobertura de clases](cruces/CodexBTodaClaseTieneUnaUveDelOcho.lean).
- [R487, representante único](cruces/CodexBLaPrimeraUveDeCadaClase.lean).
- [R488, corte y decisión](cruces/CodexBHastaDondeHabriaQueLeerLaFila.lean).
- [R489, cota uniforme en intervalos](cruces/CodexBLaEscasezDeClasesNuevas.lean).
- [R490, tramos sin novedades](cruces/CodexBHayTramosLimpiosDeCualquierLargo.lean).
- [R491, inducción y corte explícito](cruces/CodexBLaInduccionQueFaltaEnLaFila.lean).
- [R492, predicción y ventanas indistinguibles](cruces/CodexBDosHistoriasIgualesUnPasoDistinto.lean).
