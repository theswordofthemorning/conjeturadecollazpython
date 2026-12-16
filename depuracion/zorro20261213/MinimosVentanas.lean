/- La equivalencia final usa una exclusión finita explícita por cada base.
   Las garantías positivas y las salidas posteriores son incondicionales. -/
import ParidadesVentanas
import VentanasHuella
namespace MinimosVentanas
open Salidas HuellaPrefijo InduccionVecinas InduccionTresClases

def Todos (b d : Nat) := ∀ t, 0<t → Completa (b+2^d*t) (plazo (b+2^d*t))
def Minimo (b d : Nat) := ∀ f, Todos b f ↔ d≤f

theorem hereda {b d f : Nat} (g : d≤f) (w : Todos b d) : Todos b f := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le g
  intro t p
  rw [Nat.pow_add,Nat.mul_assoc]
  exact w (2^n*t) (Nat.mul_pos (Nat.pow_pos (by decide)) p)

theorem simple {b d : Nat} (h : b%32768=30805) (v : 15≤d) (a : MinimosPeso.Minimo b d) :
    Todos b d := by
  intro t g
  let k := b+2^d*t
  have e : ∃ j, k=ClasePeso.k j := by
    have u := Nat.add_sub_of_le v
    have m : k=b+32768*(2^(d-15)*t) := by
      unfold k
      rw [← Nat.mul_assoc,show 32768=2^15 by decide,← Nat.pow_add,u]
    exact ⟨b/32768+2^(d-15)*t,by unfold ClasePeso.k; omega⟩
  obtain ⟨j,p⟩ := e
  have l : 15≤plazo k := by unfold plazo altura; omega
  have c : Cruce (plazo k) (9*k+2) (81*k+20) := by
    refine directos ⟨15,15,l,l,?_⟩
    rw [p]
    exact (ClasePeso.quince j).1.trans (ClasePeso.quince j).2.1.symm
  refine Or.inr ⟨c,?_⟩
  rcases (a d).mpr (Nat.le_refl _) t g with h|h
  · exact Or.inl (FiltroPeso.apoyo (e:=0) (Or.inl ⟨rfl,rfl⟩) h)
  exact Or.inr (FiltroPeso.apoyo (e:=2) (Or.inr ⟨rfl,rfl⟩) h)

theorem borde {b d k u H : Nat} (w : Todos b (d+1)) (e : k=b+2^d*u) (l : 0<u)
    (p : plazo k=H) (n : Doble k H) : Minimo b (d+1) := by
  intro f
  refine ⟨?_,fun g => hereda g w⟩
  intro h
  apply Nat.le_of_not_lt
  intro r
  have t := hereda (by omega : f≤d) h u l
  rw [← e,p] at t
  rcases t with ⟨a,_⟩|⟨_,a|a⟩
  · exact n.1 a
  · exact n.1 a
  · exact n.2 a
-- Seis fronteras y sus salidas.
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem superior1 : Todos 12253269 42 :=
  CuarentaQuince.levantamiento

theorem primero (n : Doble 604731407530069 58) :
    Minimo 12253269 42 :=
  borde (d:=41) (u:=275) superior1 (by decide +kernel) (by decide) (by decide +kernel) n

theorem salida1 : 166225828666635<604731407530069 ∧
    iterar 135 (9*604731407530069+2)=81*166225828666635+20 ∧
    iterar 135 (81*604731407530069+20)=81*166225828666635+20 := by decide +kernel

theorem superior2 : Todos 64125013 48 :=
  simple (by decide) (by decide) MinimosPeso.segundo

theorem segundo (n : Doble 45176733826185301 66) :
    Minimo 64125013 48 :=
  borde (d:=47) (u:=321) superior2 (by decide +kernel) (by decide) (by decide +kernel) n

theorem salida2 : 14160822284510400<45176733826185301 ∧
    iterar 157 (9*45176733826185301+2)=9*14160822284510400+2 ∧
    iterar 157 (81*45176733826185301+20)=9*14160822284510400+2 := by decide +kernel

theorem superior3 : Todos 77363285 60 :=
  simple (by decide) (by decide) MinimosPeso.tercero

theorem tercero (n : Doble 1500527338245888702549 84) :
    Minimo 77363285 60 :=
  borde (d:=59) (u:=2603) superior3 (by decide +kernel) (by decide) (by decide +kernel) n

theorem salida3 : 200714903240429460869<1500527338245888702549 ∧
    iterar 98 (9*1500527338245888702549+2)=81*200714903240429460869+20 ∧
    iterar 98 (81*1500527338245888702549+20)=81*200714903240429460869+20 := by decide +kernel

theorem superior4 : Todos 98236501 63 :=
  fun _ h => CincuentaPeso.uniforme h

theorem cuarto (n : Doble 7235735362912669857877 86) :
    Minimo 98236501 63 :=
  borde (d:=62) (u:=1569) superior4 (by decide +kernel) (by decide) (by decide +kernel) n

theorem salida4 : 2*(21798050691842017368656+1)≤9*7235735362912669857877+2 ∧
    iterar 168 (9*7235735362912669857877+2)=21798050691842017368656 ∧
    iterar 168 (81*7235735362912669857877+20)=21798050691842017368656 := by decide +kernel

theorem superior5 : Todos 119863381 54 :=
  ParidadesVentanas.uniforme

theorem quinto (n : Doble 297237575526316117 69) :
    Minimo 119863381 54 :=
  borde (d:=53) (u:=33) superior5 (by decide +kernel) (by decide) (by decide +kernel) n

theorem salida5 : 50320443863037440<297237575526316117 ∧
    iterar 104 (9*297237575526316117+2)=81*50320443863037440+20 ∧
    iterar 104 (81*297237575526316117+20)=81*50320443863037440+20 := by decide +kernel

theorem superior6 : Todos 132839509 47 :=
  simple (by decide) (by decide) MinimosPeso.sexto

theorem sexto (n : Doble 6685030829717589 62) :
    Minimo 132839509 47 :=
  borde (d:=46) (u:=95) superior6 (by decide +kernel) (by decide) (by decide +kernel) n

theorem salida6 : 6533514588430418<6685030829717589 ∧
    iterar 130 (9*6685030829717589+2)=9*6533514588430418+2 ∧
    iterar 130 (81*6685030829717589+20)=9*6533514588430418+2 := by decide +kernel

#print axioms hereda
#print axioms simple
#print axioms borde
#print axioms superior1
#print axioms primero
#print axioms salida1
#print axioms superior2
#print axioms segundo
#print axioms salida2
#print axioms superior3
#print axioms tercero
#print axioms salida3
#print axioms superior4
#print axioms cuarto
#print axioms salida4
#print axioms superior5
#print axioms quinto
#print axioms salida5
#print axioms superior6
#print axioms sexto
#print axioms salida6
end MinimosVentanas
