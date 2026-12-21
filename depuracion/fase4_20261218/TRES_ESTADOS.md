# Leonas y Vicuñas · Tres estados para el signo pendiente

[Un signo](UN_SIGNO.md) · [Frontera](CONTINUACIONES.md) · [Vecino](VUELTA_VECINA.md)

Se mantienen el mapa, los padres, la noción de socio y los dos
módulos de F4-238. Al indicar \(b\) se cuentan cifras ternarias
del parámetro \(t\). La profundidad \(k\) mide cifras ternarias
**del sitio alcanzado**, disponibles por los impares ya leídos.
Aumentar \(k\) en las condiciones de abajo no cambia \(b\).

## F4-239. Reunir la información a fecha 68

En F4-214 había un aviso de signo y cinco modos. La siguiente
versión guarda sólo una de tres situaciones viables en la entrada
a un sitio de resto no nulo módulo 3.

Valor | Significado
---:|---
0 | ambos signos libres
1 | se impide 0 en el próximo sitio de resto 1, incluido el actual
2 | se impide 1 en ese sitio

Las prohibiciones se combinan por unión. El valor 3 elimina la
rama. Al leer un bit en resto 1 se verifica y consume el aviso.
En resto 2 se conserva incluso al leer el primer cero, pues afecta
al bit siguiente. Para un impar, los avisos que nacen en ese paso
se incorporan **después** de consumir los del resto 1.
[CondensarSigno](lean/CondensarSigno.lean) comprueba la coincidencia
local de las dos transiciones para toda ficha coherente viva y todas
las combinaciones de petición de signo, bit y prohibiciones nuevas.
Los controles comunes de peso y altura se aplican aparte.

Para \(x\equiv65535\bmod65536\) aún se usa el autómata del vecino
hasta 68. Se construye una sola tabla con la multiplicidad de
\((w_{68},T^{68}x\bmod3^{10},\text{aviso})\) entre los prefijos
que llegan al corte antes de aplicar su control directo.

* [Avance](control/puente68.cpp) empieza con el aviso de F4-228
  activo y resta los prefijos de F4-217 y F4-221 según se alcanzan
  sus fechas.
* [Separación](control/puenteSeparado.cpp) avanza sin ese aviso
  y descuenta por separado las retiradas de 34 y de 35 a 49 tras
  llevarlas a 68. Al final los dos prefijos de F4-229 sin resolver
  pasan del aviso libre al que prohíbe 0.

Coinciden las [652007 entradas](evidencia/ramas/puente68.sha256),
con multiplicidad total 696 397 475 836 692. A partir de 68 se
puede cambiar la tabla de continuaciones conservando el cálculo
inicial si se mantiene la profundidad 10 hasta el peso 68.

## F4-240. Más impares en la inversión interna

Poner \(S=7863w-4961j\) en la fecha \(j\) y \(Z=T^j x\).
Admitir sólo \(S>0\). En \(S\le7863\) añadir la prohibición de 0
de [F4-57](CEROS.md). Escribir
\[
 G_k(V)=\max\{7863p-4961l:T^l y=V,\quad y>0,\quad w_l(y)=p\le k\},
 \qquad k=\min(13,\max(10,w-58)).
\]
Se incluye la ruta vacía. Sólo interesan rutas de ganancia positiva,
por lo que \(l\le22\) incluso en las filas con \(k+1\). Cada impar
inverso consume un trito. El criterio depende de \(V\bmod3^k\).
Al leer un impar en el origen, el nuevo sitio es
\((3Z+1)/2\), con un trito adicional conocido. La regla de \(k\)
empieza a crecer en el peso 69 y llega a 13 en el peso 71.

Prueba | Efecto cuando se cumple
---|---
\(G_k(Z)>S\) | retirar
\(G_{k+1}(3Z+1)>S+7863\) | impedir el paso impar
\(G_k((Z-1)/2)>S-4961\) | tras el impar, prohibir 0
\(G_{k+1}(3Z+2)>S+7863\) | tras el impar, prohibir 1

Para comprobar la comparación estricta suponer que \(x\) carece de
socio y usar [F4-156](ALTURA.md) para \(x\ge65536\). Poner \(B=196608\).
Como todos los sitios del origen son al menos \(x\),
\[
  2^j B^w Z\le3^w(B+1)^w x .
\]
El exponente cuenta sólo impares. Si el destino \(V=T^l y\)
satisface \(3^a2^e V B^2\le3^g Z(B+1)^2\) y \(y\ge x\), resulta
\[
 3^{p+a}2^{j+e} B^{w+2}\le 3^{w+g}2^l(B+1)^{w+2}.
\]
En las cuatro filas \(a=0\) y \((e,g)\) vale respectivamente
\((0,0),(0,1),(1,0),(0,1)\). Para \(L\) de F4-236 usar
\((a,e,g)=(1,0,0)\). Si gana una fila interna entonces \(w\le262\),
pues \(j+e\le393\) y \(p\le14\). Vale
\(500(B+1)^{w+2}<501 B^{w+2}\). Para \(1\le d\le393\) se comprueban
ambas separaciones de \(2^d\) frente a las potencias de 3 de
exponentes \(\lfloor4961d/7863\rfloor\) y su sucesor, por el factor
\(501/500\). Con \(d=|j+e-l|\), tratando la igualdad aparte,
la ventaja estricta de la fila implica
\(501\cdot3^{w+g}2^l<500\cdot3^{p+a}2^{j+e}\), contradicción.

[PrecioSigno](lean/PrecioSigno.lean) formaliza esta prueba, incluidas
las separaciones y el encuentro que corresponde a cada fila, bajo
las hipótesis de visita, paridad y signo pertinentes. Se auditaron
los [axiomas](evidencia/ramas/axiomas.txt) y la reproducción de los
módulos con `leanchecker`.

## F4-241. El saldo en 373 bits

En 389 se exige alguna continuación de tres bits admisible,
con control directo y sin conflicto hasta 392. Para retirar una
casilla por la frontera deben fracasar las ocho continuaciones.
Con trece cifras internas se mantiene sólo esta condición necesaria.
La equivalencia de F4-214 con poder prolongar el filtro indefinidamente
se obtuvo con diez cifras internas.

* [Primera cuenta](control/unSigno.cpp) usa \(2^jZ\bmod3^k\).
  El paso par no mueve la coordenada. El impar la triplica y suma
  \(2^j\). Los máximos de inversión se forman por la posición
  del primer impar inverso. Se suman continuaciones en base \(2^{64}\).
* [Segunda cuenta](control/palabrasSigno.cpp) usa \(Z\bmod3^k\),
  enumera palabras inversas y decide por umbrales de peso. Rehace
  la transición de diez estados y la condensa al cambiar de fila.
  Las sumas están en base \(2^{32}\).

Con \(w\ge256\), incluso en 392 se tiene
\(S\ge68216>7863+14\cdot2902\). Ninguna fila nueva se activa, basta
el resto módulo 3 y se puede saturar en 258. Se conservan las
prohibiciones existentes. Cada consulta de prefijo, incluidas las
[visitas de F4-229](AVISO_PREVIO.md), se reevalúa con la misma regla.

A profundidad fija 10 se cotejan las [38282 consultas y la cabecera
larga](evidencia/ramas/10/respuestas.sha256) con F4-238. A profundidad
variable se cotejan las [38257 consultas y la cabecera larga](evidencia/ramas/13/respuestas.sha256).
La [tabla binaria](evidencia/ramas/13/ramasBinarias.csv) y sus
[restricciones](evidencia/ramas/13/ramasMixtas.csv) entran en las
mismas dos fórmulas de unión de F4-238.

[Recuentos externos](evidencia/ramas/13/unionRamas.csv).
Desigualdades estrictas por truncamiento hacia abajo. Cada padre
recibe el mismo peso en la media.

\(b\) | Peor padre, menor si hay empate | Cobertura mínima | Media | Mejoran frente a F4-238
---:|---:|---:|---:|---:
0 | 65535 | >99,999952634852 % | >99,999995682168 % | 6800
12 | 327679 | >99,999955332336 % | >99,999996187347 % | 6800
14 | 327679 | >99,999955425997 % | >99,999996197556 % | 6800

En todos los niveles quedan casillas en cada padre. No se demuestra
el crecimiento ilimitado del mínimo de la criba con signo.

Para reproducir, desde esta carpeta usar `bash control/comprobarRamas.sh puentes 4`
para F4-239 y `bash control/comprobarRamas.sh profundo 4` para las
dos cuentas de trece cifras, en serie por memoria. Los módulos locales
se verifican con `ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0-rc2 bash control/comprobarRamas.sh formal 1`.
La prueba local en Lean y el recuento externo se distinguen en las
tandas de la fase.
