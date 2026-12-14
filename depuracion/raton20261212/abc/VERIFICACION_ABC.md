# Verificación local de abc para el caso de un solo par

[Certificado independiente de abc para C=1](../UN_PAR_DE_ROZIER.md) · [Reducción a cuatro niveles](../NIVELES_DE_ROZIER.md) · [Enunciados y axiomas observados](evidencia_abc.txt)

El 13 de diciembre de 2026 se compiló la prueba en Lean de la forma clásica de abc para enteros positivos en la [revisión 0a7d702 de OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC). La [declaración principal](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean#L41-L59) tiene además una variante con constante multiplicativa. Se trata de un trabajo distinto del anuncio de Alpöge. La prueba que se necesitaba aquí sólo exige una constante para cada ε positivo. No se comprobó la versión efectiva ni se da por revisado el manuscrito completo.

La misma instalación sirve para [unir dos tramos de imitación](UNIONES_CAMALEONAS.md) con referencias enteras no positivas y para acotar el número de tramos de las quince fases.

## Qué se usó

La [definición del radical](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Basic.lean) es el producto de los primos distintos que dividen el argumento. Para a,b,c positivos con a+b=c y a,b coprimos, la proposición `Conjecture` pide que para cada ε>0 haya M>0 independiente de la terna con

    c ≤ M · rad(abc)^(1+ε).

[El cierre local](RozierVerificado.lean) usa `Rational.reduction finite_obstruction` para proporcionar exactamente esa proposición. [La deducción](RozierDesdeABC.lean) la aplica a 1+3^k A=2^l B. El mapa, el peso y [la terna](../UnParRozier.lean) se importan del laboratorio. Si j=k+l y 0<n<2^j con s(j,n)=j−1, entonces n+1=2^k A, A<2^l y B≤3^k. Como rad(3^k A·2^l B)≤6AB y AB≤3^j se obtiene

    2^j ≤ 12 M n (6·3^j)^ε.

Para δ>0 se elige ε=δ/2 y se usa 3≤2². Esto prueba el [teorema 2.1 de Rozier](https://arxiv.org/html/2306.15284v2#S2) en la forma siguiente.

**Para todo δ>0 existe K>0 tal que, para j≥2, 0<n<2^j y exactamente una entrada par en los índices 0,…,j−1 del atajo T, se tiene n≥K·2^((1−δ)j).** La constante es uniforme en la posición del par. La declaración `UnParRozier.un_par` ya no recibe abc como hipótesis. No se obtiene una constante numérica utilizable con este enunciado, ni una pérdida sólo polinómica. No cubre las proporciones intermedias.

## Coste y alcance de los controles

Medición con Ryzen 5 1600 de seis núcleos físicos, 16 GB de RAM, Linux y tres procesos de Lean a un hilo cada uno. Se usó una carpeta temporal fuera del repositorio. El Lean 4.32.2 del laboratorio se conserva.

| Tramo | Medición |
|---|---:|
| Descargar e instalar Lean 4.34.1 aislado | 285,61 s |
| Obtener fuentes de Mathlib y sus ocho dependencias directas del manifiesto | 84,93 s |
| Obtener 4051 archivos precompilados de la caché de Mathlib | 93,74 s |
| Compilar los 507 módulos de OpenAI y consultar los axiomas | 645,85 s |
| Volver a compilar la parte del laboratorio y enlazar la prueba | 19,66 s |
| Espacio total ocupado, incluidas las cachés | 7,2 GiB |

Algunas descargas se solaparon. No se deben sumar las filas como un tiempo total medido. La compilación principal registró 4455748 KiB de máximo residente por proceso según GNU time. Esa cifra no mide la RAM simultánea de todo el grupo.

Se cotejaron los 507 archivos fuente con los objetos Git de la revisión indicada, se fijó [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) y se usaron sus binarios en caché. Se inspeccionaron las definiciones, los tipos y `#print axioms`. Las declaraciones principales dependen sólo de propext, Classical.choice y Quot.sound, sin sorryAx. Es una comprobación local con el núcleo de Lean y las dependencias indicadas. No se ejecutó Comparator ni un verificador de núcleo independiente.

Como revisión adicional se intentó repetir todos los módulos a la vez con `leanchecker`. Se detuvo esa ejecución al quedar menos de 1 GiB de memoria disponible. Con un hilo se repitieron satisfactoriamente los cinco módulos finales de [la evidencia](evidencia_abc.txt) en 45,66 s y 3735192 KiB. Esta segunda revisión reutiliza los módulos importados y el mismo núcleo.

## Reproducción

El [programa](verificar_abc.py) admite una instalación limpia en una carpeta vacía ajena al repositorio. Requiere Git, curl, Python 3, elan y acceso a las descargas. Desde esta carpeta se puede usar

```sh
trabajo=$(mktemp -d)
python3 -B verificar_abc.py --trabajo "$trabajo" --procesos 3 --modo completo
```

`local` recompila los módulos de OpenAI con fuentes y caché ya preparadas. `enlace` reutiliza sus .olean para recompilar los módulos locales y consultar los axiomas finales. La opción `--repetir` añade la segunda revisión de los cinco módulos finales. La medición inicial compiló en orden de dependencias según quedaban tareas listas. El programa de reproducción agrupa los módulos por niveles, lo que puede variar la duración. Se probó el modo enlace sobre la instalación inicial. La descarga limpia del programa consolidado queda por repetir en otra carpeta.
