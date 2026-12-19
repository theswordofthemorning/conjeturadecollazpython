import RetiroDirecto
import LimitesComunes
import MediaDeClase
import PruebaEstable
import CuentaCompleta
import TablasInversas

/-!
  Enunciados con las tablas de Banthia y los certificados propios
  incorporados. Se distinguen el módulo de la muestra y el de la respuesta.
-/
namespace Ratón
open Finset CollatzLocal CollatzLocal.Five CollatzLocal.Ceiling
open Raices Reinicios IgualdadIdentitaria QuinceMenos Longitud
open Auditoria Auditoria.Arbol
open scoped Classical
noncomputable section
variable {M r N m d X K t : ℕ} {P V : ℕ → Prop}
set_option exponentiation.threshold 1000000

theorem banda_padre (hr : r∈pendientes) (N : ℕ) :
    N / 2^(Destino.gasto (peso 16 r)+405924) ≤ cantidadAP Banda.Cumple N MF r :=
  Destino.padre hr (by decide) Flexible.fuerte N

theorem banda_progresion (hM : 0<M) (hr : r<2^(7*M^2)) (N : ℕ) :
    N / 2^(12*M^2+405924) ≤ cantidadAP Banda.Cumple N M r :=
  Destino.general hM hr (by decide) Flexible.fuerte N

theorem banda_movil (hn : 512≤N) (hs : Hasta (freno 1) (2^405924) N M r) :
    N ≤ 2*(2^405924)*cantidadAP (CollatzLocal.Pace.Deadline 10.42819 3.47607) N M r :=
  RelojComun.pago Flexible.fuerte (Nat.two_pow_pos _) hn hs

theorem masa_minimo (hm : Minimo m) :
    3 ≤ (costeP (rim m):ℝ)*atomo m ∧ 3 ≤ (costeP (rim m):ℝ)*Raices.carga (m%MF) :=
  ⟨piso_atomo Tronco.datos hm, piso_padre Tronco.datos hm⟩

theorem lectura_directa (h : Destino.Cabe M r t K)
    (hx : 0<X) (hd : X<2^(19+d)) (hn : 2^K*techoP (rim X)≤N) :
    Destino.Recoge M r N d X (2^K*costeP (rim X)) :=
  Destino.recoge h Tronco.datos hx hd hn

theorem lectura_padre (hr : r<MF) (hx : 0<X) (hd : X<2^(19+d))
    (hn : 2^(Destino.gasto (peso 16 r))*techoP (rim X)≤N) :
    Destino.Recoge MF r N d X (2^(Destino.gasto (peso 16 r))*costeP (rim X)) :=
  Destino.recoge_padre hr Tronco.datos hx hd hn

theorem momento_por_clase (hx : 0<m) :
    Futuro.repite m ↔ Summable (Futuro.momento (Identicos m)) :=
  Futuro.clase Tronco.datos hx

theorem media_por_clase {A R : ℕ → ℕ} (hx : 0<m) (hs : Subpotencia A R) :
    Futuro.Medias (Identicos m) A R ↔ Futuro.repite m :=
  Futuro.medias_clase Tronco.datos hx hs

theorem certificado (hp : Estable P) (hv : ∀ y, V y → P y)
    (hs : Certifica.admite X N M r)
    (hc : 2*costeP (rim X)*cantidadAP (fun y => ¬ V y) N M r<N) :
    ∀ x, 0<x → x≤X → P x :=
  Certifica.prueba Tronco.datos hp hv hs hc

#print axioms banda_padre
#print axioms banda_progresion
#print axioms banda_movil
#print axioms masa_minimo
#print axioms lectura_directa
#print axioms lectura_padre
#print axioms momento_por_clase
#print axioms media_por_clase
#print axioms certificado
end
end Ratón
