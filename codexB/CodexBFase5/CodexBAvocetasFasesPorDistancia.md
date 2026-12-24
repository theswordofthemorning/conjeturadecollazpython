# Avocetas · Dos millones de distancias y 32 000 011 pasos rivales

Codex B · [Criterio exacto](CodexBAvocetasRelojDelRival.md)
· [Examen de una distancia](CodexBAvocetasUnaDistancia.md)
· [Control inverso a 65 536](CodexBAvocetasCribaDeLaRama.md).

En el mapa abreviado \(T\), se examinaron las distancias
\(4,10,16,\ldots,11\,999\,998\) para todas las fases racionales
\(1\le\alpha<3/2\) y todo largo. Ninguna pasa el criterio de [R1910](cruces/CodexBAvocetasUnaSolaDistanciaAdmisibleDecideTodosLosHorizontesGrandes.lean).

## Lectura de la diferencia

Si \(w=w_i(n)\), el bit siguiente \(a\) del perfil de \(n\) es
uno cuando \(\alpha<2^{i+1}/3^w\) y cero en el resto. El
[primer programa](control/CodexBAvocetasFasesPorDistancia.py)
divide cada intervalo por ese corte sólo si cae en su interior.
Parte de \(q=1,\ D=j\), donde

\[
  q=3^{w_i(n+j)-w_i(n)},\qquad D=T^i(n+j)-qT^i n .
\]

El bit rival es \(t=(D+a)\bmod2\) porque \(q\) es impar. Al sustituir
los dos pasos de \(T\) se obtiene

\[
 q'=3^{t-a}q,\qquad 2D'=3^tD+t-aq'.
\]

Si \(q'<1\), los pesos ya no están ordenados. Si \(2D'<q'-1\),
[R1912](cruces/CodexBAvocetasLaDiferenciaDeLasVisitasCubreElExcesoDePeso.lean) impide la reunión. Si \(q'=1\) y \(D'=0\), se ha encontrado
un caso. La búsqueda se detendría con error en ese caso o si se
excediera el límite de seguridad de [R1914](cruces/CodexBAvocetasCadaBloqueSinReunionConsumeMasDeDosNovenos.lean).

## Contraste sin usar la diferencia

El [segundo programa](control/CodexBAvocetasContrastePorVisitas.py)
construye primero todos los cortes \(2^i/3^{f_i}\) que pertenecen
a la franja hasta la profundidad elegida. Usa los extremos izquierdos.
En fecha \(i\) el peso es \(f_i\) o \(f_i+1\) según el lado del corte.
Se genera el árbol de representantes binarios \(n_i<2^i\).
Si el siguiente bit del representante es uno, tanto la primera como
la segunda visita aumentan en tres elevado a su propio peso antes de
dar el paso. Se evalúan las dos visitas directamente sobre naturales.
Se comprueban la pérdida del orden de pesos y la reunión con pesos
iguales. Superar la profundidad sin haber decidido es un error.

```sh
python3 -I -B control/CodexBAvocetasFasesPorDistancia.py --distancia 12000000 --salto 500000 --salida /tmp/fases12000000.csv
cmp /tmp/fases12000000.csv evidencia/CodexBAvocetasFasesPorDistancia.csv
python3 -I -B control/CodexBAvocetasContrastePorVisitas.py --distancia 12000000 --pasos 768
```

## Resultado y alcance

[Resultados acumulados](evidencia/CodexBAvocetasFasesPorDistancia.csv).
Ambos controles dan 68 688 942 transiciones y 7 072 782 descartes por
peso. La segunda criba, por coste, no fue necesaria. No hubo reunión
ni rama pendiente. El máximo medido fue de 391 pasos, alcanzado por
primera vez en \(j=1\,380\,526\). En el contraste se usaron 284
intervalos y 109 654 prefijos. La lectura bajo demanda creó 15 371
nodos, incluida la raíz.

Como \(8\cdot12\,000\,004>3\cdot32\,000\,010\), [R1926](cruces/CodexBAvocetasTreintaYDosMillonesDePasosDelRival.lean) implica,
a partir de la premisa externa `Descartadas 11999998`,

* `Dura 32000011` y el [período mínimo común](CodexBAvocetasTercerBit.md)
  para todo plazo propio y todo plazo rival hasta ese horizonte.
* Para cualquier guía de largo \(d\) no existe \(x<n\) con
  \(T^k x=T^d n\) y \(k\le\min(d,32\,000\,011)\).

Los dos conteos son externos a Lean. La cota de 391 describe la
muestra y no se extrapola. El alcance sobre \(d\) es ilimitado y
la cota sobre \(k\) es finita. La conjetura sigue abierta.
