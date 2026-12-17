/- Tramo entero de la restricción por períodos. La cobertura hasta V,
   el producto en un ciclo y el paso a fracciones se justifican aparte. -/
import CotaReloj
namespace UmbralVuelta
open CotaReloj

def V : Nat := 3*2^31

theorem potencias :
    (3*V+1)^8 < 2^13*V^8 ∧
    2^176251 < 3^111202 ∧
    2^125743*(24*V-7*79335) > 3^79335*(24*V) ∧
    125743*111202=176251*79335+1 := by decide +kernel

theorem ventana {p e : Nat}
    (a : 176251*p < 111202*(p+e)) (b : 79335*(p+e) < 125743*p) :
    190537≤p ∧ 111457≤e ∧ 301994≤p+e := by
  have x : 1≤111202*e-65049*p := by omega
  have y : 1≤46408*p-79335*e := by omega
  have h : p=79335*(111202*e-65049*p)+111202*(46408*p-79335*e) := by omega
  have k : e=46408*(111202*e-65049*p)+65049*(46408*p-79335*e) := by omega
  omega

def tabla (h m r : Nat) :=
  let X := 81*2^(h+1)-60
  let H := 6*h/5
  Cabe X (V-1) H m ∧ ¬Cabe X (V-1) H (m+1) ∧
    (r-1)*m<111457 ∧ 111457≤r*m

instance (h m r : Nat) : Decidable (tabla h m r) := by
  unfold tabla Cabe
  infer_instance

theorem filas : tabla 26 45 2477 ∧ tabla 27 49 2275 ∧ tabla 30 62 1798 ∧
    tabla 35 82 1360 ∧ tabla 40 103 1083 ∧ tabla 50 144 775 ∧
    tabla 60 185 603 ∧ tabla 100 349 320 ∧ tabla 128 463 241 ∧
    tabla 256 988 113 ∧ tabla 512 2038 55 ∧ tabla 1024 4137 27 := by decide +kernel

theorem limite {h m r a : Nat} (t : tabla h m r) (g : 0<a)
    (c : a+1≤81*2^(h+1)-60) (v : V≤UltimaHoja.ultima (Salidas.iterar (6*h/5) a)) :
    PesoPrefijo.pares a (6*h/5)+PesoFlechas.B (Salidas.iterar (6*h/5) a)≤m := by
  have z := techo g v
  exact maximo (Nat.le_trans z (Nat.mul_le_mul_left _ c)) t.2.1
end UmbralVuelta
#print axioms UmbralVuelta.potencias
#print axioms UmbralVuelta.ventana
#print axioms UmbralVuelta.filas
#print axioms UmbralVuelta.limite
