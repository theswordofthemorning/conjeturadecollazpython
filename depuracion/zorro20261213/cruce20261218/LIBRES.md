# Cuándo una uve se extiende a toda una familia

[Ritmo](RITMO.md) · [Ternas](TERNAS.md) · [Listas crecientes](LISTAS.md)

Se comparan \(x=au+b\), \(y=cu+e\) para el **mismo** \(u>0\).
Los coeficientes son naturales, \(a,c>0\). Usamos los dos mapas y
relojes de [Ritmo](RITMO.md). Llamar tempranas a las fechas que cumplen

\[
 T:\quad d i+50E\le\ln u,\qquad C:\quad v s+55E\le\ln u,
 \qquad d=\ln2-\tfrac12\ln3,\quad v=\tfrac13\ln(4/3).
\]

Para coeficientes fijos, con \(k=\lfloor\log_2 u\rfloor\), sirve
\(E=2L(\lfloor\log_2(2k+2)\rfloor,2k+2)\). Con coeficientes elegidos
después de observar \(u\), se usa el margen \(E(h,u)\) de la extensión
simultánea de [Ritmo](RITMO.md), exigiendo \(0<h,\ k<2^h\) y
\(\max(a+b,c+e)\le2^h\). En cada versión se excluye un conjunto de
parámetros con suma de \(1/u\) finita. Con coeficientes fijos o con
\(h=o(k)\), para cada \(\varepsilon>0\) fijo y \(u\) suficientemente
grande caben todas las fechas con \(d i\le(1-\varepsilon)\ln u\)
y las de C con \(v s\le(1-\varepsilon)\ln u\).

## Una sola congruencia

Si \(T^i x=T^j y\) con ambas fechas tempranas, entonces

\[
 a\,3^{w_i(x)}2^j=c\,3^{w_j(y)}2^i.
\]

Por tanto para **cada** \(u'\ge0\) con \(au'\equiv au\bmod 2^i\)
se tiene también \(cu'\equiv cu\bmod 2^j\). Las paridades y los
relojes de los dos lados se conservan. Las dos expresiones con \(u'\)
se reúnen a las mismas fechas \(i,j\). Una vez obtenido el certificado,
los nuevos parámetros pueden ser pequeños y no se les impone un
control del ritmo.

Para una uve \(C^s x=C^t y\) con las dos fechas clásicas tempranas,
basta imponer \(au'\equiv au\bmod 2^{s+1}\). Otra opción es imponer
las dos congruencias con \(2^s\) a la izquierda y \(2^t\) a la derecha.
Si la uve es par se avanza un paso común antes de convertirla a T.
La identidad del paso anterior permite volver a los relojes iniciales.

**Por qué se igualan las pendientes.** Hasta la cita temprana en \(z\)
cada entrada permanece por encima de \(\exp(49E)\) para T. Por el
control del perfil \(|i-j|\le24E\). De ahí
\(M=\exp(25E)\ge\max(a2^{(j-i)_+},c2^{(i-j)_+})\). Sean
\(P=au\,3^{w_i(x)}/2^i\) y \(Q=cu\,3^{w_j(y)}/2^j\). Cada término
de redondeo se estima por la ganancia de un sufijo, usando que la
ganancia multiplicada por la entrada del sufijo es a lo sumo \(z\).
La reserva de altura da

\[
 P\le z,\quad 2M(z-P)<z,\qquad Q\le z,\quad 2M(z-Q)<z.
\]

Ordenando \(w_i(x)\ge w_j(y)\) se tiene \(mP=nQ\) para
\(m=c2^{(i-j)_+}\le M\) y \(n=a2^{(j-i)_+}3^{w_i-w_j}\).
Si \(n\ge m+1\) o \(n\le m-1\), una de las dos aproximaciones
falla. Así \(m=n\).

- [MargenLibre](lean/MargenLibre.lean), [EncuentroAlto](lean/EncuentroAlto.lean),
  [Reserva](lean/Reserva.lean), [Rigidez](lean/Rigidez.lean)
  y [RigidezC](lean/RigidezC.lean).
- [Sublineal](lean/Sublineal.lean), [DosPlazos](lean/DosPlazos.lean),
  [ProgresionAlta](lean/ProgresionAlta.lean), [ProgresionC](lean/ProgresionC.lean)
  y [CitaBinaria](lean/CitaBinaria.lean).

## Familias de potencias de tres

Si \(a=3^r,c=3^p\) la identidad obliga a \(i=j\) y
\(r+w_i(x)=p+w_j(y)\). En C obliga a \(r+s=p+t\).
Para \(l+1\) temprano en T son equivalentes las siguientes pruebas.

1. Algún par de relojes de T con ambos índices a lo sumo \(l\) da una uve.
2. Algún par de relojes de C da una uve hasta \(l+w_l(x)\) y \(l+w_l(y)\)
   respectivamente.
3. Para todo \(u'\equiv u\bmod 2^l\), ambas ramas coinciden en el paso
   \(l\) de T con iguales exponentes acumulados, incluidos \(r,p\).

Aquí se consideran dos ramas con la reserva de altura correspondiente.
Los plazos clásicos del punto 2 se fijan desde el mismo \(l\).
En el caso extremo de la alineación a \(l+1\) se vuelve al punto
común en \(l\). Pruebas en [Citas](lean/Citas.lean) y
[DosRelojes](lean/DosRelojes.lean).

Si una propiedad se conserva bajo T desde una altura \(m\) y distingue
dos ramas de una lista con a lo sumo dos estados, clasifica la lista
entera mientras las ramas permanezcan altas. Bajo los controles de
[Listas](LISTAS.md), toda pareja que discrepa carece de uve a
**cualquier** par de fechas tempranas en T o en C. Dos propiedades
activas de esa clase inducen la misma partición, aunque puedan invertir
los colores. Véanse [Apartadas](lean/Apartadas.lean),
[ParticionLocal](lean/ParticionLocal.lean), [AltaLista](lean/AltaLista.lean)
y [Telescopio](lean/Telescopio.lean).

Para \(q\equiv19\bmod24\), los pares \(4q-2,4q-1\) sin uve en los
plazos reducidos por \(\varepsilon\) tienen suma de \(1/q\) divergente.
Esto sigue ocurriendo al exigir la discrepancia de visita a un objetivo
fijo \(a>8,\ 3\nmid a\), incluido cualquier miembro fijado del piloto.
En cambio la finitud de esa suma bajo la marca del mínimo y las
condiciones de `Barrera` equivale al retiro del padre. Las dos
proposiciones formales están separadas en [FilaLibre](lean/FilaLibre.lean).
La visita al objetivo puede dejar de ser cierta después de pasar por él.

## Control finito de las citas

Se comparan todas las formas distintas con \(a>0,\ a+b\le5\) y todos
los pares de fechas 0 a 7 en dos bandas completas de \(2^8\) parámetros.
Se cuentan citas por pareja de formas y relojes. Un mismo par puede
dar varias. En C se clasifican las pendientes después de alinear.

| Parámetros | Mapa | Con pendientes iguales | De ellas a distinta hora | Con pendientes distintas |
|---|---|---:|---:|---:|
| 1 a 256 | T | 23.604 | 17.536 | 6.407 |
| 1 a 256 | C | 20.748 | 17.272 | 3.757 |
| \(2^{50}\) a \(2^{50}+255\) | T | 23.604 | 17.536 | 0 |
| \(2^{50}\) a \(2^{50}+255\) | C | 20.748 | 17.272 | 0 |

Para cada coincidencia de pendientes se comprueban el representante
mínimo del parámetro y un avance por el período permitido. El ensayo
muestra el riesgo de extrapolar una coincidencia cualquiera. Los grandes
márgenes teóricos son asintóticos.

```bash
python3 -B -I control/relojes.py --bits 15 --coef 5 --reloj 7
```

[Control](control/relojes.py) · [Salida](evidencia/relojes.txt)
