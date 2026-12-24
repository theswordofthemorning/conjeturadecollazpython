import CodexBRelojDeLosTres

/- Codex B · R305. Si el texto consta sólo de treses, la
   diferencia con signo obedece dos congruencias suficientes y necesarias
   al fijar los tipos iniciales 2 y 8. -/
namespace CodexBDistanciaEntreDosRachas
open CodexBTodasLasUniones (Sitio)
open CodexBOchoFilas (U largo)
open CodexBPalabrasDeCincoLetras (tiempo cuenta mantiene cotas suma)
open CodexBCuatroCifrasYElExtremo (cifra Igual codigo compara)
open CodexBRetornoDeLetras (sitio)
open CodexBLaDistanciaDeLosTres (D Racha tamano cadena costo enlaces)
open CodexBDiferenciaDeDosLecturas (Ocurre simetria opuesta traslada)
open CodexBRelojDeLosTres (reloj a_derecha copia)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {x y n i j k r L P : ℕ} {d : ℤ}
set_option maxHeartbeats 1750000

def Puro (r : ℕ) (d : ℤ) := (9:ℤ) ∣ d-6 ∧ (2:ℤ)^(5*r/2) ∣ 29*d-12

theorem quita {a b : ℕ} (c : a.Coprime b) (h : (a:ℤ) ∣ (b:ℤ)*d) :
    (a:ℤ) ∣ d := by
  rw [Int.natCast_dvd,Int.natAbs_mul] at h
  rw [Int.natCast_dvd]
  exact c.dvd_of_dvd_mul_left h

theorem junta (a : (9:ℤ)∣d) (b : (2:ℤ)^j∣d) : (9:ℤ)*2^j∣d := by
  have c := (show Nat.Coprime 9 2 by decide).pow_right j
  have h := c.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp a)
    (Int.natCast_dvd.mp (by push_cast;exact b : ((2^j:ℕ):ℤ)∣d))
  have f := Int.natCast_dvd.mpr h
  push_cast at f
  exact f

theorem toma (p : Sitio x) (g : Racha x r) : (2:ℤ)^(5*r/2) ∣ (D x:ℤ) := by
  exact_mod_cast dvd_trans (pow_dvd_pow 2
    (show 5*r/2≤costo x r by unfold costo;omega)) ((cadena p).mp g)

theorem restos (p : Sitio x) (q : Sitio y) (g : Racha x r) (h : Racha y r)
    (a : x%9=2) (b : y%9=8) : Puro r ((y:ℤ)-x) := by
  have f := (tamano p).2.2
  have u := (tamano q).2.2
  refine ⟨by omega,?_⟩
  rw [show (29:ℤ)*(y-x)-12=9*(D y-D x:ℤ) by omega]
  exact dvd_mul_of_dvd_right (dvd_sub (toma q h) (toma p g)) _

theorem misma {e : ℤ} (h : Puro r d) (g : Puro r e) :
    (9:ℤ)*2^(5*r/2)∣d-e := by
  apply junta
  · obtain ⟨u,v⟩ := h
    obtain ⟨a,b⟩ := g
    omega
  have m := dvd_sub h.2 g.2
  rw [show (29:ℤ)*d-12-(29*e-12)=29*(d-e) by ring] at m
  have a := quita (d:=d-e) ((by decide : Nat.Coprime 2 29).pow_left (5*r/2)) (by
    push_cast;exact m)
  push_cast at a
  exact a

theorem realiza (h : Puro r d) : Ocurre r d := by
  obtain ⟨x,y,p,q,g,a,u,v⟩ := copia (k:=r) (fun _=>3) (by intros;decide) r
  have b : Racha y r := fun i l=>(g i l).symm.trans (a i l)
  obtain ⟨c,e⟩ := a_derecha p q a b u v
  have t := misma h (restos p q a b c e)
  apply traslada p q g
  · rw [(reloj p a).1,(reloj q b).1]
    unfold costo
    rw [c,e]
    norm_num
    omega
  rw [(reloj q b).1,costo,e]
  simpa using t

end CodexBDistanciaEntreDosRachas
#print axioms CodexBDistanciaEntreDosRachas.quita
#print axioms CodexBDistanciaEntreDosRachas.junta
#print axioms CodexBDistanciaEntreDosRachas.toma
#print axioms CodexBDistanciaEntreDosRachas.restos
#print axioms CodexBDistanciaEntreDosRachas.misma
#print axioms CodexBDistanciaEntreDosRachas.realiza
