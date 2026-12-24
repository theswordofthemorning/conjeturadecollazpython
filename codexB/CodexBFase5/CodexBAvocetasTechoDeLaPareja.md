# Avocetas · Plazo mínimo para encontrar otra fecha admisible

Codex B · R1717–1718 · [Frontera de las pendientes](CodexBAvocetasRazonDos.md)
· [La última pareja de 44 bits](CodexBAvocetasPareja44.md)
· [Calendario](evidencia/CodexBAvocetasCalendario44.csv).

Para dos ramas firmes del atajo reunidas a plazos \(d,k\), con
pesos \(u,v\), sea \(1\le\rho=2^k3^u/(2^d3^v)<2\).
Trabajamos con sus copias y con largos de cola común \(h=i+1\)
hasta el primer cruce de ambas. Para un índice inicial \(i\)
con \(v\le m_{k+i}\), buscamos un largo posible entre \(i+1\)
e \(i+B\) inclusive.

Por [R1717](cruces/CodexBAvocetasElPlazoMinimoDeLasFechasPosiblesParaDosRamas.lean) el menor \(B\) que funciona para todo índice inicial
así condicionado es el [plazo óptimo](CodexBAvocetasTechoDelRetorno.md)
del intervalo \((\rho/2,1]\). Las esperas más largas vuelven
arbitrariamente tarde. Omitir cualquier prefijo inicial conserva
el mismo mínimo.

## La familia que contiene a los dos últimos firmes de 44 bits

Para \(9455+16384t\) y \(11967+20736t\) se tiene
\((d,u,k,v)=(14,11,8,7)\) y \(\rho/2=81/128\). El certificado es
\((a,r,b,s)=(2,1,1,1)\), con \(P=4/3\), \(Q=3/2\).
Su producto es mayor que \(128/81\). El plazo óptimo es tres.

[R1718](cruces/CodexBAvocetasElSiguienteCrucePosibleDeLaParejaDeCuarentaYCuatro.lean) da también una regla para pasar al siguiente largo. Si
\(h\) es posible, se toma \(x=R_{7+h}\) y el siguiente será
\[
 \begin{cases}
 h+2&\text{si }4x\le3,\\
 h+1&\text{si }243<256x,\\
 h+3&\text{en el resto de los casos}.
 \end{cases}
\]
Las tres bandas tienen ancho positivo. En particular vuelven a
aparecer tanto los largos consecutivos como los saltos de tres.

El [control por fases](evidencia/CodexBAvocetasRetornos.csv)
usa como índice absoluto \(7+h\) y arranca su barrido en cero.
En la fila `pareja44` se coteja el calendario a partir del índice
10, que corresponde al primer largo con \(v\le m_{7+h}\).
El primer largo que además entra en la franja es \(h=4\).
El testigo observado en el mapa tiene \(h=674\).
Un paso al siguiente largo cambia necesariamente el parámetro
que sirve de testigo.
