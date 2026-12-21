# Ratón y Leonas · Cota de llegada a 1 con los dos relojes

[De dónde sale cada porcentaje](LECTURA.md) · [Objetivos variables](TRONCO.md) · [Cada padre](DIRECTA.md) · [Controles](CONTROL.md)

**19 de diciembre de 2026 · [Verificación completada](CIERRE.md).**
Lean aceptó `fuerte`, `todos` y `clase_de_uno` con las tablas incorporadas.

<details><summary>Aviso histórico previo al cierre</summary>

**Alcance de la verificación.** La unión final con las tablas externas
está pendiente de recompilación. La cota siguiente se usa bajo las
premisas explícitas de [Recuento](lean/Recuento.lean) mientras dure
esa comprobación.

</details>

## Suceso y denominador

Sea \(A(N)\) el número de enteros **impares** \(n\) con \(N/3<n<N\)
que cumplen simultáneamente las dos condiciones siguientes.

* Por el mapa clásico C, \(n\) visita 1 en a lo sumo
  \(\lfloor10{,}42818\ln n\rfloor\) pasos.
* Por \(S(x)=(3x+1)/2^{v_2(3x+1)}\) desde el impar \(n\), visita 1 en
  a lo sumo \(\lfloor3{,}47606\ln n\rfloor\) pasos.

C duplica el número de operaciones del paso impar de T en el sentido
de que \(T(x)=(3x+1)/2\) en impares ocupa dos pasos clásicos. En los
pares los dos mapas toman \(x/2\). Se continúa después de 1.

| Resultado | Garantía de llegadas a 1 |
| --- | --- |
| [Banthia, AllSizes](https://github.com/anotb/collatz-density-local/blob/13d5a77337e26bec24e11c0b70c441deddf3a15c/Level/Count/AllSizes.lean) | \(A(N)\ge\lfloor N/2^{414806}\rfloor\) |
| [CuentaCompleta](lean/CuentaCompleta.lean) | \(A(N)\ge\lfloor N/2^{405924}\rfloor\) |
| Misma cuenta si \(N\ge512\) | \(N\le2^{405924} A(N)\) |

El denominador de la cota mejora en un factor \(2^{8882}\). Sigue
siendo enorme, con 122 196 cifras decimales. El límite de \(A(N)/N\)
es \(\operatorname{atomo}(1)/3\), por [BandaReloj](lean/BandaReloj.lean).
Así queda \(3\le2^{405924}\operatorname{atomo}(1)\), donde
\(\operatorname{atomo}(1)\) es la densidad natural de los enteros
que llegan a 1. La [cifra superior al 99,9 %](VISITAS.md) se refiere
a visitar un intervalo mucho más grande que el punto 1.

## La parte tomada de Banthia

La fuente fijada es la revisión `13d5a77337e26bec24e11c0b70c441deddf3a15c`
de [collatz-density-local](https://github.com/anotb/collatz-density-local/tree/13d5a77337e26bec24e11c0b70c441deddf3a15c).
Se conservan las declaraciones de [procedencia](banthia/NOTICE)
y [licencia](banthia/LICENSE). Las fuentes externas se identifican por
[SHA-256](banthia/fuentes.sha256). Se utilizan, entre otras, las pruebas
de selección de \(G\) con 600 trits, del paso a \(F\) con 2400, las
leyes locales y el certificado del árbol inverso `NewTree`. Para cada
resto de \(F\), `Offers` garantiza familias que visitan un receptor a
escala suficiente. Los resultados de partida, incluido el de Kenny Lau
y su formalización por Axiom Math, se citan en el aviso.

El concepto central es `Deficit F q R C x`. Para una clase
\(u=i+3j\bmod 3^{q+R}\), con \(i=1,2\), se pide una palabra de T de
\(C\) pasos, \(R\) de ellos impares, que al invertir desde \(u\) dé
un receptor en \(F\bmod 3^q\). Si \(B_i\) cuenta las clases sin esa
palabra para el dígito \(i\), la exigencia es

\[
 B_i^{65536}2^x\le(3^{q+R-1})^{65536}.
\]

Por tanto \(x\) mide el ahorro en unidades de \(1/65536\) de bit.
\(C\) en los parámetros de `Deficit` mide pasos del atajo.

## Primer cambio, el reloj de arranque

En \(G\) se dispone de \(10000|G|\ge138\cdot3^{559}\) y un sufijo
de 41 trits. `Fold.Header.seed114` basta en 846 pasos para obtener
la fracción de fallos \(1040/1041\) como máximo. Su potencia 65536,
multiplicada por \(2^{90}\), es a lo sumo 1. Con ello
[Arranque846](lean/Arranque846.lean) inicia la fila 6 del certificado
de Banthia 276 pasos antes. [RelojTabla](lean/RelojTabla.lean) propaga
la nueva referencia sin tocar las leyes ni las posiciones de la tabla.
La fila 182 deja

\[
 (q,R,C,x)=(2400,\ 2402,\ 313028,\ 26083328).
\]

[Reconstrucción independiente](control/tabla_inversa.py) de
[188 filas y 148 998 celdas](evidencia/tabla_inversa.csv).

## Segundo cambio, permitir dos plazos anteriores distintos

[CosteFlexible](lean/CosteFlexible.lean) conserva el argumento local
de pérdida y ruido. Para terminar un tramo usa un dato previo. Para
bifurcar usa dos previos que pueden provenir de recorridos distintos.
Es útil escribir los cálculos exactos para poder auditar la búsqueda.

Tomar un predecesor \((R,C,x)\), \(2\le b\le100\), ancho \(D\),
polígono \((s,t)\), \(p=(D-91)t\), \(u=D(s+t)\) y \(R'=R+13b\).
Se exige \(2400+R'\le12000\) y
\(317(2399+R')\le200((b-1)D+238)\). Las leyes de Banthia permiten
estas dos salidas para el nuevo déficit \(y\).

* `cerrar` termina en \(R'\), tiempo \(C+63+bD\), con
  \[
  y=\left\lfloor
  \frac{u(50x-65536)-50p\cdot155\cdot65536}{50(u-p)}
  \right\rfloor .
  \]
* `unir` usa también \((R',S,z)\). Termina en \(R'+13\), tiempo
  \(\max(C+63+bD+123,S+278)\), con
  \[
  y=\left\lfloor
  \frac{143u(50x-65536)+50\cdot1790p z}{50(143u+1647p)}
  \right\rfloor .
  \]

La [búsqueda](control/reloj_inverso.cpp) escoge caminos. Su calidad
óptima no interviene en la validez. [Polígonos](control/poligonos.cpp)
reconstruye los extremos de cada segmento por binomios de GMP.
Hay [318 opciones](evidencia/poligonos.csv) entre 183 y 500, y se
usan 162. [Saltos](control/saltos.py) recalcula las fórmulas enteras
sobre 34 404 vértices, incluidos el inicial, 146 terminaciones y
34 257 bifurcaciones. [Diccionario](lean/Diccionario.lean) y
[VerificaSaltos](lean/VerificaSaltos.lean) permiten que el núcleo de
Lean compruebe los datos [generados](evidencia/saltos.sha256). Se obtiene

\[
 (q,R,C,x)=(2400,\ 8434,\ 417321,\ 111279984).
\]

## Tercer cambio, el corte del árbol y el precio de recepción

[Hojas](lean/Hojas.lean) corta el árbol de 5 en \(3^{10834}\).
Hay al menos \(31\cdot2^{15467}\) hojas separadas en
\([3^{10834}/4,3^{10834})\), de resto 2 módulo 3. Cada hoja vuelve a 5
con a lo sumo 627 690 pasos impares. El número de clases que fallan
para ese último dígito es a lo sumo \(30\cdot2^{15467}\) por el
déficit anterior. Al ser distintas y menores que \(3^{10834}\), quedan
al menos \(2^{15467}\) hojas con ruta.

[Receptores](lean/Receptores.lean) sitúa cada receptor \(t\) entre
\(2^{410064}\) y \(2^{417321+3804}\). La cota inferior paga los dos
relojes. Para \(N\ge2^{399922+417321+3804}\) se aplican las familias
garantizadas, con coste \(2^{266}t\) por hoja. Las familias se separan
por la visita a hojas distintas del corte. Así el precio final es

\[
 417321+3804+266-15467=405924.
\]

Entre 512 y ese umbral se usa `sprout_interpolate` de Banthia.
Por debajo de 512 el piso de la cota es cero. Los mismos certificados
de ruta y pesos sirven para [cambiar el destino](TRONCO.md).
