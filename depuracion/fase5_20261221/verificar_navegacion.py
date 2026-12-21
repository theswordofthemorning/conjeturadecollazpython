"""Controles locales de lectura y navegación. Requiere Playwright y Chromium."""

import argparse
from pathlib import Path

from playwright.sync_api import sync_playwright

from generar_mapa import SALIDA


def comprobar_dibujo(pagina):
    # Un cruce de líneas en blanco no debe parecer un enlace a otra pieza.
    errores = pagina.evaluate("""() => {
        const errores = [];
        const cajas = [...document.querySelectorAll('#todo .nodo')].map(n => ({
            id: n.dataset.id,
            x: n.transform.baseVal.getItem(0).matrix.e,
            y: n.transform.baseVal.getItem(0).matrix.f,
            ancho: Number(n.querySelector("rect").getAttribute("width")) / 2,
            alto: Number(n.querySelector("rect").getAttribute("height")) / 2
        }));
        for (const n of nodos) {
            const v = document.querySelector('.nodo[data-id="'+n.id+'"] .v-texto');
            if (Boolean(v) !== (anteriores(n.id).filter(confirmado).length > 1))
                errores.push("V incorrecta en "+n.id);
        }
        for (const p of document.querySelectorAll(".arista")) {
            const {de,a} = p.dataset;
            const longitud = p.getTotalLength();
            for(let i=0; i< longitud; i+=2) {
                const q = p.getPointAtLength(i);
                const malo = cajas.find(c => c.id !== de && c.id !== a &&
                    Math.abs(q.x-c.x)<c.ancho+3 && Math.abs(q.y-c.y)<c.alto+3);
                if(malo) {errores.push(de+" → "+a+" toca "+malo.id); break;}
            }
        }
        return errores;
    }""")
    assert not errores, errores


def comprobar_fichas(pagina):
    problemas = pagina.evaluate("""() => {
        let fallos=[];
        for (const n of nodos) {
            history.replaceState(null,"","#"+n.id);
            navegar();
            if ($("centro").querySelector("h2").textContent!==n.nombre)
                fallos.push("Nombre de "+n.id);
            for (const [lado, lista] of [["origen",anteriores(n.id)],["destino",siguientes(n.id)]]) {
                const tarjetas = [...$(lado).querySelectorAll(".tarjeta")];
                if(tarjetas.length!==lista.length)fallos.push("Cantidad en "+n.id);
                tarjetas.forEach((t,i)=>{
                    const e=lista[i];
                    const id=lado==="origen"?e.de:e.a;
                    if(t.querySelector(".ir").hash!=="#"+id ||
                        t.querySelector(".cita a").getAttribute("href")!==e.fuente.ruta ||
                        t.querySelector("p").textContent!==e.motivo)fallos.push(n.id+" / "+id);
                });
            }
            if(n.afirmaciones.length){
                abrirFicha(n,"registro");
                const fichas=[...document.querySelectorAll("#afirmaciones article")];
                if(fichas.length!==n.afirmaciones.length)fallos.push("Registro de "+n.id);
                fichas.forEach((f,i)=>{
                    const a=n.afirmaciones[i];
                    if(!f.textContent.includes(a.enunciado)||!f.textContent.includes(a.estado)
                    || !f.textContent.includes(a.notas))fallos.push(a.clave);
                });
                if($("registros").scrollWidth>$("registros").clientWidth+1)fallos.push("Diálogo "+n.id);
                cerrarFicha();
            }
            if (document.documentElement.scrollWidth>innerWidth+1)
                fallos.push("Ancho de "+n.id);
        }
        history.replaceState(null,"","#arbol");
        navegar();
        return fallos;
    }""")
    assert not problemas, problemas


def comprobar_pantalla(navegador, ancho, alto):
    pagina = navegador.new_page(viewport={"width": ancho, "height": alto}, offline=True)
    pagina.set_default_timeout(4500)
    incidencias = []
    pagina.on("pageerror", lambda error: incidencias.append(str(error)))
    pagina.on("request", lambda peticion: incidencias.append(peticion.url)
              if peticion.url.startswith(("http:", "https:")) else None)
    pagina.goto(SALIDA.as_uri())
    pagina.locator("#arbol").wait_for()
    assert pagina.evaluate("document.documentElement.scrollWidth<=innerWidth+1")
    comprobar_dibujo(pagina)
    comprobar_fichas(pagina)
    pagina.locator("#propuestas").uncheck()
    assert pagina.locator(".inferida").count() == 0
    pagina.locator("#propuestas").check()
    pagina.locator("#ampliar").click()
    pagina.locator("#ajustar").click()
    assert pagina.evaluate("$('todo').scrollHeight<=$('todo').clientHeight+2")
    pagina.locator("#mas").click()
    pagina.locator("#menos").click()
    pagina.keyboard.press("Escape")
    pagina.locator("#ubicar").select_option("quince")
    pagina.wait_for_url("**#arbol/quince")
    pagina.locator('#todo .selec[data-id="quince"]').wait_for()
    pagina.locator("#alcance").select_option("pasado")
    assert pagina.locator('.nodo[data-id="camino"]:not(.tenue)').count()
    pagina.locator("#alcance").select_option("futuro")
    assert pagina.locator('.nodo[data-id="saldo"]:not(.tenue)').count()
    pagina.locator('#todo [data-id="quince"]').click()
    pagina.locator("#destino .expandir").click()
    pagina.locator("#destino .cita").first.wait_for()
    pagina.locator(".ver-afirmaciones").click()
    pagina.locator("#filtrar").fill("zorro_reduccion_6800")
    assert pagina.locator("#afirmaciones article:visible").count() == 1
    pagina.keyboard.press("Escape")
    pagina.locator("#buscar").fill("zorro_reduccion_6800")
    pagina.locator("#buscar").press("Enter")
    pagina.locator("#registros .seleccionada").wait_for()
    pagina.locator("#cerrar").click()
    pagina.locator("#navfases").click()
    pagina.locator("#tipo").select_option("uve")
    pagina.locator('[data-fase="3"]').click()
    pagina.locator('#lista a[href="#quince"]').click()
    pagina.locator('#origen a[href="#tres"]').click()
    pagina.locator("#situar").click()
    pagina.wait_for_url("**#arbol/tres")
    pagina.locator("#navrama").click()
    pagina.wait_for_url("**#tres")
    pagina.locator("#centro h2", has_text="Tres Cimas").wait_for()
    pagina.locator("#buscar").fill("murcielagas")
    pagina.locator("#buscar").press("Enter")
    pagina.wait_for_url("**#murcielagas")
    pagina.locator('#origen a[href="#raton"]').click()
    pagina.wait_for_url("**#raton")
    pagina.locator("#centro h2", has_text="Los frentes de Ratón").wait_for()
    assert pagina.locator("#destino .tarjeta").count() == 3
    pagina.go_back()
    pagina.wait_for_url("**#murcielagas")
    pagina.locator("#centro h2", has_text="Murciélagas").wait_for()
    assert not incidencias, incidencias
    pagina.close()
    print(f"Navegación local verificada en {ancho} × {alto}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--navegador", type=Path, help="Ejecutable local de Chromium")
    argumentos = parser.parse_args()
    ruta = str(argumentos.navegador) if argumentos.navegador else None
    with sync_playwright() as entorno:
        navegador = entorno.chromium.launch(executable_path=ruta, headless=True)
        for ancho, alto in [(1440, 900), (820, 900), (390, 844), (320, 680)]:
            comprobar_pantalla(navegador, ancho, alto)
        navegador.close()


if __name__ == "__main__":
    main()
