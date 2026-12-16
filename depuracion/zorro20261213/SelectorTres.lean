/- Selección de las progresiones y condiciones necesarias a fechas 0 y 4. -/
import ProgresionesVisitante
namespace SelectorTres
open Salidas ProgresionesVisitante

def grupo : Nat → List Fila
  | 1 => [⟨2,0,9,1⟩,
          ⟨2,0,81,10⟩,
          ⟨8,0,27,1⟩,
          ⟨8,6,243,190⟩]
  | 2 => [⟨1,0,9,2⟩,
          ⟨1,0,81,20⟩,
          ⟨4,0,27,2⟩,
          ⟨4,2,243,137⟩,
          ⟨8,3,27,11⟩,
          ⟨8,7,81,74⟩,
          ⟨8,1,243,38⟩,
          ⟨8,5,729,479⟩]
  | 4 => [⟨4,3,27,22⟩,
          ⟨4,1,243,76⟩,
          ⟨8,1,81,13⟩,
          ⟨8,7,729,661⟩]
  | 5 => [⟨4,2,9,5⟩,
          ⟨4,0,81,5⟩]
  | 7 => [⟨8,6,9,7⟩,
          ⟨8,4,81,43⟩]
  | 8 => [⟨2,1,27,17⟩,
          ⟨2,1,243,152⟩,
          ⟨4,1,81,26⟩,
          ⟨4,3,729,593⟩,
          ⟨8,2,27,8⟩,
          ⟨8,4,81,44⟩,
          ⟨8,5,243,161⟩,
          ⟨8,0,243,8⟩,
          ⟨8,2,729,206⟩,
          ⟨8,3,2187,890⟩]
  | _ => []

set_option maxHeartbeats 1000000
theorem agrupacion (r : Nat) (g : r<9) :
    grupo r=(tabla 3).filter (fun p => p.b%9==r) := by
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem seleccion (k z : Nat) : Reloj k 3 z ↔ ∃ p ∈ grupo (z%9), Dato p k z := by
  rw [progresiones,agrupacion _ (Nat.mod_lt _ (by decide))]
  constructor
  · rintro ⟨p,u,t⟩
    refine ⟨p,List.mem_filter.mpr ⟨u,?_⟩,t⟩
    have a : ∀ f ∈ tabla 3, f.a%9=0 := by decide +kernel
    obtain ⟨v,_,rfl⟩ := t
    have b := Nat.dvd_mul_right_of_dvd (Nat.dvd_of_mod_eq_zero (a p u)) v
    rw [beq_iff_eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd b,Nat.zero_add,Nat.mod_mod]
  rintro ⟨p,u,t⟩
  exact ⟨p,(List.mem_filter.mp u).1,t⟩

def normal (k : Nat) : Bool := k%9!=2 && k%9!=8 && k%27!=4 && k%27!=15
def especial (k : Nat) : Bool := k%27==7 || k%27==13 || k%27==22 || k%27==25
def permitido (k : Nat) : Bool := normal k && (k%16!=14 || especial k)

theorem cero {k : Nat} (h : ¬ContactoX k 20 3) : normal k=true := by
  have f : ¬Reloj k 3 (9*k+2) := fun e => h ⟨0,by decide,e⟩
  rw [progresiones] at f
  simp only [normal,Bool.and_eq_true,bne_iff_ne]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> intro t <;> apply f
  · exact ⟨⟨1,0,81,20⟩,by decide +kernel,k/9,
      by change 1*(k/9)+0<k; omega,by change 9*k+2=81*(k/9)+20; omega⟩
  · exact ⟨⟨8,7,81,74⟩,by decide +kernel,k/9,
      by change 8*(k/9)+7<k; omega,by change 9*k+2=81*(k/9)+74; omega⟩
  · exact ⟨⟨8,1,243,38⟩,by decide +kernel,k/27,
      by change 8*(k/27)+1<k; omega,by change 9*k+2=243*(k/27)+38; omega⟩
  · exact ⟨⟨4,2,243,137⟩,by decide +kernel,k/27,
      by change 4*(k/27)+2<k; omega,by change 9*k+2=243*(k/27)+137; omega⟩

theorem cuatro {k : Nat} (h : ¬ContactoX k 20 3) (g : k%16=14) : especial k=true := by
  let m := k/16
  have e : iterar 4 (9*k+2)=9*m+8 := by
    rw [show 9*k+2=16*(9*m+8) from by unfold m; omega]
    exact Copa.dobles 4 _
  have f : ¬Reloj k 3 (9*m+8) := fun r => h ⟨4,by decide,by rw [e]; exact r⟩
  rw [progresiones] at f
  have r := cero h
  have t : 16*m+14=k := by unfold m; omega
  apply Classical.byContradiction
  intro u
  apply f
  have casos : ∀ i ∈ List.range 27, normal (16*i+14)=true → especial (16*i+14)≠true →
      i%3=1 ∨ i%3=0 ∨ i%9=2 ∨ i=17 := by decide +kernel
  have eq : (16*(m%27)+14)%27=k%27 := by
    rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,t]
  have eq9 : (16*(m%27)+14)%9=k%9 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27),eq,Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 27)]
  have z := casos (m%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by unfold normal at *; rw [eq9,eq]; exact r) (by unfold especial at *; rw [eq]; exact u)
  rw [Nat.mod_mod_of_dvd m (by decide : 3 ∣ 27),Nat.mod_mod_of_dvd m (by decide : 9 ∣ 27)] at z
  rcases z with s|s|s|s
  · exact ⟨⟨2,1,27,17⟩,by decide +kernel,m/3,
      by change 2*(m/3)+1<k; omega,by change 9*m+8=27*(m/3)+17; omega⟩
  · exact ⟨⟨8,2,27,8⟩,by decide +kernel,m/3,
      by change 8*(m/3)+2<k; omega,by change 9*m+8=27*(m/3)+8; omega⟩
  · exact ⟨⟨4,1,81,26⟩,by decide +kernel,m/9,
      by change 4*(m/9)+1<k; omega,by change 9*m+8=81*(m/9)+26; omega⟩
  · exact ⟨⟨8,5,243,161⟩,by decide +kernel,m/27,
      by change 8*(m/27)+5<k; omega,by change 9*m+8=243*(m/27)+161; omega⟩

theorem condicion {k : Nat} (h : ¬ContactoX k 20 3) : permitido k=true := by
  simp only [permitido,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
  by_cases g : k%16=14
  · exact ⟨cero h,Or.inr (cuatro h g)⟩
  exact ⟨cero h,Or.inl g⟩

#print axioms seleccion
#print axioms condicion
end SelectorTres
