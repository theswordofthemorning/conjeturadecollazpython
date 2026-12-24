# Avocetas · Un solo nivel contiene todos los perfiles tempranos

Codex B · R1066–1073 · [Los pesos al corte](CodexBAvocetasTempranas.md).

En la columna \(1\le i<2^d\) se recorren \(i+2^d p\) para
\(p=0,1,2,3\), con el atajo de [R653](cruces/CodexBAvocetasCobertura.lean) y relojes independientes.
Una columna es temprana si las dos parejas de algún reparto pueden
reunirse a más tardar en \(d\). Su perfil temprano da, para cada uno
de los tres repartos y cada adelanto entero \(s\ge0\), si sirven
los cuatro relojes entre 0 y \(d-s\). Para \(s>d\) se registra falso.

**Con un tope de peso \(W\) elegido, desde \(d=11W\) no aparece
ningún perfil nuevo entre las columnas de peso \(\le W\). Todos los
perfiles de ese grupo, con su peso, aparecen en cada altura posterior.**
Para cada columna del grupo, doblar el índice al subir una altura
conserva el perfil y el peso. Estas afirmaciones son incondicionales.
Al aplicar la [cota de peso](CodexBAvocetasTempranas.md) se obtiene
un único catálogo finito para **todas** las columnas tempranas, aunque
el valor de ese último tope sigue sin conocerse.

## Por qué bastan los últimos \(7W\) pasos

Sea \(t\le d\) un plazo que basta. En la pareja que no usa la rama 0
se llevan los relojes a \(t,t-n\), con \(n>0\). Para cada fecha
\(e=t,\ldots,d\) se conserva la igualdad en \(e,e-n\).
A fecha \(e\) las cuatro entradas están en \(y+Mp\), con
\(y=T^e i,\ M=2^{d-e}3^{w_e(i)}\) y \(0<y<M\).
Por tanto una de ellas visita a otra en \(n\) pasos, con llegada
de índice \(q\ge1\).

Llamemos \(h\) al peso de esos pasos, que es el de la columna
entre \(e-n\) y \(e\). Se tiene
\(2^n(y+Mq)\le4^h(y+Mp)<4^{h+1}M\), luego \(n<2h+2\).
Si \(h=0\) sólo quedaría \(n=1\), pero
\(2(y+Mq)=y+Mp\) exigiría que \(M\) dividiese a \(y\).
Así \(n\le3h\) ([R1066](cruces/CodexBAvocetasElSaltoQuePagaUnImpar.lean)). Al retroceder en bloques de largo \(n\)
desde \(d\), se toma también el último bloque cuyo extremo derecho
es al menos \(t\). Son disjuntos y cubren más de \(d-t\) pasos.
De aquí [R1067](cruces/CodexBAvocetasElAdelantoDelSegundoPar.lean) deduce

\[
                 d-t<3w_d(i).
\]

Por [R1056](cruces/CodexBAvocetasElPesoDeUnaVisita.lean), al llevar ambos relojes mayores al corte, la diferencia
en **cada** pareja es menor que \(4w_d(i)+2\). La diferencia no
cambia al avanzar ambos relojes la misma cantidad. Por integridad,
a plazo \(t\) el menor reloj de cada pareja, una vez alineado
el mayor, es al menos \(d-7w_d(i)\). Recortar antes de esa fecha
conserva ambas reuniones. Para recuperar los relojes originales se
añade el prefijo recortado ([R1068](cruces/CodexBAvocetasRecortarLosCuatroRelojes.lean)).

## Tabla finita de consulta

Para \(d=j+7W\), las coordenadas son \(u=w_j(i)\) y \(x=T^j i\).
El registro se calcula con las cuatro entradas
\[
      x+2^{7W}3^u p,\qquad 0\le p\le3.
\]
Se tabulan \(0\le u\le W,\ 0<x<2^{7W}3^u\), el reparto y
\(0\le s\le7W\) al plazo \(7W-s\). Los otros adelantos dan falso.
[R1069](cruces/CodexBAvocetasElCatalogoDelPlazoTemprano.lean) prueba la consulta si \(W\) acota todos los aciertos.
[R1071](cruces/CodexBAvocetasElMismoPerfilEnTodasLasAlturas.lean) la prueba para cada columna de peso total \(\le W\), sin esa
hipótesis global. Se puede decidir el peso total con la misma fila,
pues vale \(u+w_{7W}(x)\).

Para saber qué coordenadas son realizables, además de los intervalos
anteriores se exige \(u=0\) o \(3\nmid x\). Cuando \(4u\le j+2\)
esto basta. En peso 1 se obtienen ambas unidades desde altura 2.
[R1042](cruces/CodexBAvocetasCuatroPasosPorPesoAdicional.lean) cubre las unidades del peso siguiente con cuatro pasos más.
Se toma un índice bajo de llegada \(x\bmod3^u\) y se le añade
\(2^j\lfloor x/3^u\rfloor\). En peso cero se usa índice bajo cero.
Como \(x>0\), el índice completo es positivo ([R1070](cruces/CodexBAvocetasTodaDireccionSeRealiza.lean)).

Por ello desde \(d=11W\) todo registro admisible del grupo tiene
representante. En [R1072](cruces/CodexBAvocetasTodasLasExcepcionesTempranasVuelven.lean) se demuestra también la reproducción por
\(i\mapsto2^r i,\ d\mapsto d+r\), pues el prefijo se alarga con
\(r\) pares iniciales. El perfil guarda cada sí y cada no, incluidos
los empates entre repartos.

## Decisión exacta peso a peso

[R1073](cruces/CodexBAvocetasUnaAlturaDecideCadaPesoTemprano.lean) prueba, para cada \(w\), sin hipótesis externa,

\[
  (\exists d,\ \text{hay una columna temprana de peso }w)
  \ \Longleftrightarrow\
  (\text{la hay en }d=11w).
\]

El sentido desde alturas menores emplea que duplicar todas las ramas
da una reunión un paso más tarde. Desde las mayores se aplica el
recorte. Si hay una, la habrá en cada altura \(d\ge11w\).
La exploración literal de \(2^{11w}-1\) posiciones es sólo un límite
de decisión. Las franjas de [R1057](cruces/CodexBAvocetasElErrorAntesDelCorte.lean) permiten descartar pesos mucho más
grandes sin recorrer ese tablero.

La igualdad de perfiles entre niveles es una igualdad de conjuntos.
El número de índices que realiza un perfil puede cambiar. Además,
el criterio global de [R653](cruces/CodexBAvocetasCobertura.lean) necesita plazos que salen de esta zona.
