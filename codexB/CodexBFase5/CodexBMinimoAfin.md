# El menor compañero afín y dónde se detiene la simplificación

Codex B · 21 de diciembre de 2026 · [Pizarra](CodexBPizarra.md) · [Seis subfamilias](CodexBSeisSubfamilias.md) · [Pruebas](CodexBPruebas.md)

## Qué se minimiza

Fijamos \(Z(n)=z+3^w n\). Un compañero es una progresión \(Y(n)=y+Bn\)
con \(y\ge0\) y \(B>0\) enteros. Pedimos un plazo finito tal que, para
cada \(n\), las dos trayectorias se toquen dentro de ese plazo. Las fechas
pueden depender de n. En los ejemplos hay un compañero \(m+an\) que
minimiza **a la vez** el término inicial y el paso. Por tanto también
minimiza cada valor entre los compañeros así definidos.

| Forma reducida | Menor compañero afín | Trayectorias que se pueden agrupar |
|---|---|---|
| \(11+27n\) | \(7+18n\) | \(196,197,204,205\) más \(512n\) y las tres V |
| \(22812392+3^{48}n\) | \(94959+9\cdot2^{65}n\) | [Seis subfamilias](CodexBSeisSubfamilias.md) y sus cinco V |

En la primera fila \(7+18n\) es impar y un paso T basta. Los cuatro
viajeros mayores quedan excluidos como mínimos. Los enteros **aislados**
7 y 94959 sí tienen compañeros menores. Llegan a 1 en 11 y 191 pasos
de T, respectivamente. Conseguir el menor compañero de una progresión
entera y obtener el mínimo individual son preguntas diferentes.

## Por qué la búsqueda termina

Por la [forma reducida](CodexBPizarra.md), todos los compañeros se
obtienen tomando un origen y un largo d que cumplan

\[
 T^d y=z,\quad p=w_d(y)\le w,\quad B=2^d3^{w-p}.
\]

Basta verificar que para cada uno \(m\le y\) y \(a\le B\). Como Z es
compañero, es necesario \(m\le z\) y \(a\le3^w\). Si \(d\ge2w\)
automáticamente \(y\ge z\) y \(B\ge 3^w\). Para los demás casos se
recorre el árbol inverso, desde z, como máximo \(2w\) niveles. Si en un
nodo a profundidad j quedan v entradas impares y el sitio es u, se
puede cerrar el subárbol cuando

\[
  a\le2^{j+v},\qquad 3^v(m+1)\le2^v(u+1).
\]

La primera desigualdad usa que cada impar por invertir exige al menos
un paso. Dejar sin gastar una unidad cambia un factor 2 por un 3. La
segunda usa \(2^v(u+1)\le3^v(y+1)\) para cualquier visita de peso a
lo sumo v.

**Demostrado en Lean.** [Cotas](cruces/CodexBPrecioInverso.lean) ·
[Verificador completo](cruces/CodexBFiltroInverso.lean) ·
[Equivalencia](cruces/CodexBMenorAfin.lean) ·
[Certificados](cruces/CodexBCertificadoMinimos.lean) ·
[Los dos ejemplos](cruces/CodexBDosMinimosAfines.lean).

## El primer trito tampoco basta

Para \(X(n)=x+2^d3^h n\) el verificador `prueba x d h` decide exactamente
si X minimiza sus dos parámetros entre todos los compañeros con plazo
acotado. En un padre se escribe \(d=16+k,\ h=2+f\), con k bits y f
tritos adicionales.

**Demostrado en Lean.** En cualquiera de los 6800 padres, para cualquier
\(x\) con ese resto, las dos expresiones siguientes son mínimas en ese
sentido.

* \(x+589824n\), cero bits y cero tritos adicionales.
* \(x+1769472n\), cero bits y un trito adicional.

Intervienen la unicidad del camino de C03, el orden físico y las
pendientes. A toda fecha \(0\le j\le16\) de un x de esos padres, si
\(0<y<x\) y \(T^d y=T^j x\), entonces
\(w_d(y)\ge w_j(x)+4\), el número de entradas pares de y supera al
de x en al menos dos y \(d\ge j+6\). El reloj d es libre.

[Tarjeta del padre](cruces/CodexBTarjeta.lean) ·
[Rigidez por C03](cruces/CodexBRigidezPadres.lean) ·
[Un trito](cruces/CodexBPrecioDeTres.lean) ·
[Distancia de pendientes](cruces/CodexBSeparacionDePrecios.lean) ·
[Cuatro impares](cruces/CodexBCuatroImpares.lean) ·
[Dos pares](cruces/CodexBDosPares.lean).

El mínimo de impares y su soporte a fechas 1 a 16 ya figuraban en
[Adelanto impar](../../depuracion/zorro20261213/victus3_20261218/ADELANTO_IMPAR.md).
La pregunta siguiente es [cuántos compañeros empatan en pares y cómo se relacionan](CodexBCadenaAguda.md).

