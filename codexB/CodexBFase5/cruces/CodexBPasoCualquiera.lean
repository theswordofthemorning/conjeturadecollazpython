import CodexBElegidaPorFila

/- Codex B · En un paso positivo cualquiera primero se extraen
   las potencias de 2 y 3. El resto coprimo reaparece como el
   mismo factor en todos los pasos competidores. -/
namespace CodexBPasoCualquiera
open Salidas Reinicios CodexBElegidaPorFila CodexBMenorPaso
open CodexBReduccionClasica CodexBMenorAfin CodexBPendientesImpares
attribute [local irreducible] T iterar peso
variable {x a y B z w k d u b n : ℕ}

theorem descompone (p : 0<a) : ∃ d h k, a=2^d*(3^h*k) ∧ Odd k ∧ ¬3∣k := by
  obtain ⟨d,v,g,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  have f := Nat.odd_iff.mp g
  obtain ⟨h,k,l,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show v≠0 by omega) 3 (by decide)
  exact ⟨d,h,k,rfl,(Nat.odd_mul.mp g).2,l⟩

theorem cambia (p : 0<B) (s : Odd k) :
    Clasica y B x (2^d*(3^u*k)) ↔
      Clasica y B (iterar d x) (3^(peso d x+u)*k) := by
  obtain ⟨i,b,t,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  have g : Odd (3^u*k) := ((by decide : Odd (3:ℕ)).pow).mul s
  have f : Odd (3^(peso d x+u)*k) := ((by decide : Odd (3:ℕ)).pow).mul s
  have e := clasica (x:=y) (d:=i) (y:=iterar d x) (e:=0) t f
  simp only [pow_zero,one_mul,forma,iterar,peso] at e
  rw [clasica t g,e,forma,forma,pow_add,mul_assoc]

theorem resta (g : ¬3∣k) (e : 3^d*b=3^w*k) :
    d≤w ∧ b=3^(w-d)*k := by
  have h : d≤w := by
    by_contra! l
    have t : 3^w*3∣3^w*k := by
      rw [←e,←pow_succ]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
    exact g (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)
  refine ⟨h,Nat.mul_left_cancel (by positivity : 0<3^d) ?_⟩
  rw [e,←mul_assoc,←pow_add,Nat.add_sub_of_le h]

theorem separa (s : Odd k) (g : ¬3∣k) :
    (0<B ∧ Clasica y B z (3^w*k)) ↔ ∃ C, Ruta z w y C ∧ B=C*k := by
  have f : Odd (3^w*k) := ((by decide : Odd (3:ℕ)).pow).mul s
  constructor
  · rintro ⟨l,v⟩
    obtain ⟨d,b,t,rfl⟩ := Nat.exists_eq_two_pow_mul_odd l.ne'
    have e := clasica (x:=y) (d:=d) (y:=z) (e:=0) t f
    simp only [pow_zero,one_mul,forma,iterar,peso,Prod.mk.injEq] at e
    obtain ⟨r,h⟩ := e.mp v
    obtain ⟨c,u⟩ := resta g h
    exact ⟨_,⟨d,r,c,rfl⟩,by rw [u,mul_assoc]⟩
  rintro ⟨C,v,rfl⟩
  have l := positiva v
  have p := Nat.odd_iff.mp s
  refine ⟨Nat.mul_pos l (by omega),?_⟩
  obtain ⟨d,r,c,rfl⟩ := v
  have t : Odd (3^(w-peso d y)*k) := ((by decide : Odd (3:ℕ)).pow).mul s
  have e := clasica (x:=y) (d:=d) (y:=z) (e:=0) t f
  simp only [pow_zero,one_mul,forma,iterar,peso,Prod.mk.injEq] at e
  rw [mul_assoc,e]
  exact ⟨r,by rw [←mul_assoc,←pow_add,Nat.add_sub_of_le c]⟩

theorem lista (s : Odd k) (g : ¬3∣k) :
    (0<B ∧ Clasica y B x (2^d*(3^u*k))) ↔
      ∃ C, Ruta (iterar d x) (peso d x+u) y C ∧ B=C*k := by
  rw [←separa s g]
  exact ⟨fun ⟨p,h⟩=>⟨p,(cambia p s).mp h⟩,fun ⟨p,h⟩=>⟨p,(cambia p s).mpr h⟩⟩

end CodexBPasoCualquiera
#print axioms CodexBPasoCualquiera.descompone
#print axioms CodexBPasoCualquiera.cambia
#print axioms CodexBPasoCualquiera.resta
#print axioms CodexBPasoCualquiera.separa
#print axioms CodexBPasoCualquiera.lista
