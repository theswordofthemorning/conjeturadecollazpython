import CodexBOrdenDelMapa
import CodexBCartografia

/- Codex B · La carta hasta D abarca todos los visitantes en todas
   las fechas 0 a D, sus etiquetas, todos los pesos, todas las
   igualdades y el orden completo. Un sitio admite varios nombres. -/
namespace CodexBCartaEntera
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBTrasladaCita (mueve)
open CodexBBiyectaCita (centro avanza revierte)
open CodexBOrdenDelMapa (limite orden)
attribute [local irreducible] T iterar peso
variable {D M x y z v t i j n X Y Z : ℕ}

structure Nombre where
  i : ℕ
  j : ℕ
  r : ℕ
  p : ℕ
  q : ℕ

structure Lee (D M x : ℕ) (a : Nombre) (y : ℕ) : Prop where
  izq : a.i≤D
  der : a.j≤D
  cita : iterar a.j y = iterar a.i x
  resto : y%(2^a.j*M)=a.r
  centro : peso a.i x=a.p
  brazo : peso a.j y=a.q

abbrev Datos := Nombre → Nombre → Prop

def carta (D M x : ℕ) : Datos := fun a b=>
  ∃ y z, Lee D M x a y ∧ Lee D M x b z ∧ y≤z

variable {a b : Nombre}

theorem representa (h : i≤D) (l : j≤D) (e : iterar j y = iterar i x) (M : ℕ) :
    ∃ a, Lee D M x a y ∧ a.i = i ∧ a.j=j :=
  ⟨⟨i,j,y%(2^j*M),peso i x,peso j y⟩,⟨h,l,e,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem separa (p : Lee D M x a y) (q : Lee D M x a z) : y=z := by
  have u : y ≡ z [MOD 2^a.j] :=
    (show y ≡ z [MOD 2^a.j*M] from p.resto.trans q.resto.symm).of_dvd (dvd_mul_right _ _)
  suffices ∀ u v, u≤v → u ≡ v [MOD 2^a.j] → iterar a.j u = iterar a.j v → u=v by
    rcases le_total y z with h|h
    · exact this _ _ h u (p.cita.trans q.cita.symm)
    exact (this _ _ h u.symm (q.cita.trans p.cita.symm)).symm
  intro s r l e g
  obtain ⟨c,t⟩ := (Nat.modEq_iff_dvd' l).mp e
  rw [show r=s+2^a.j*c by omega,(alzar _ _ _).1] at g
  have : c=0 := Nat.eq_zero_of_le_zero (by
    have := Nat.le_mul_of_pos_left c (by positivity : 0<3^peso a.j s)
    omega)
  subst c
  simp only [mul_zero] at t
  omega

theorem visible (p : Lee D M x a y) : carta D M x a a :=
  ⟨y,y,p,p,le_rfl⟩

theorem compara (p : Lee D M x a y) (q : Lee D M x b z) :
    carta D M x a b ↔ y≤z := by
  refine ⟨?_,fun h=>⟨y,z,p,q,h⟩⟩
  rintro ⟨Y,Z,f,g,l⟩
  rwa [separa f p,separa g q] at l

theorem bajo (_h : a.j≤D) (x y n : ℕ) :
    mueve x a.i D a.j y (M*n)%(2^a.j*M)=y%(2^a.j*M) := by
  unfold mueve CodexBTrasladaCita.factor
  rw [show ∀ A, 2^a.j*A*(M*n)=2^a.j*M*(A*n) by intro;ring]
  exact Nat.add_mul_mod_self_left _ _ _

theorem par (h : a.i≤D) (l : a.j≤D) (n : ℕ) :
    Lee D M (x+6^D*(M*n)) a (mueve x a.i D a.j y (M*n)) ↔ Lee D M x a y := by
  constructor
  · intro v
    have c := v.cita
    rw [(avanza l _ _ _ _).1,(centro h _ _).1] at c
    refine ⟨h,l,Nat.add_right_cancel c,?_,?_,?_⟩
    · rw [←bajo (M:=M) l x y n];exact v.resto
    · rw [←(centro h x (M*n)).2];exact v.centro
    rw [←(avanza l x a.i y (M*n)).2];exact v.brazo
  intro v
  refine ⟨h,l,?_,?_,?_,?_⟩
  · rw [(avanza l _ _ _ _).1,(centro h _ _).1,v.cita]
  · rw [bajo l,v.resto]
  · rw [(centro h _ _).2,v.centro]
  rw [(avanza l _ _ _ _).2,v.brazo]

theorem retira (f : Lee D M (x+6^D*(M*n)) a Y) :
    ∃ y, Lee D M x a y ∧ Y=mueve x a.i D a.j y (M*n) := by
  obtain ⟨y,rfl,_⟩ := revierte f.izq f.der f.cita
  exact ⟨y,(par f.izq f.der _).mp f,rfl⟩

theorem traslada (g : limite D≤x) (M n : ℕ) :
    carta D M (x+6^D*(M*n))=carta D M x := by
  funext a b
  apply propext
  constructor
  · rintro ⟨Y,Z,p,q,h⟩
    obtain ⟨y,f,rfl⟩ := retira p
    obtain ⟨z,e,rfl⟩ := retira q
    exact ⟨y,z,f,e,(orden g f.izq f.der f.cita e.izq e.der e.cita _).mp h⟩
  rintro ⟨y,z,p,q,h⟩
  exact ⟨_,_,(par p.izq p.der n).mpr p,(par q.izq q.der n).mpr q,
    (orden g p.izq p.der p.cita q.izq q.der q.cita _).mpr h⟩

theorem misma (g : limite D≤x) (q : limite D≤X) (l : x ≡ X [MOD 6^D*M]) :
    carta D M x=carta D M X := by
  suffices ∀ u v, limite D≤u → u≤v → u ≡ v [MOD 6^D*M] →
      carta D M v=carta D M u by
    rcases le_total x X with w|w
    · exact (this _ _ g w l).symm
    exact this _ _ q w l.symm
  intro u v h e f
  obtain ⟨n,s⟩ := (Nat.modEq_iff_dvd' e).mp f
  rw [mul_assoc] at s
  rw [show v=u+6^D*(M*n) by omega]
  exact traslada h M n

end CodexBCartaEntera
#print axioms CodexBCartaEntera.representa
#print axioms CodexBCartaEntera.separa
#print axioms CodexBCartaEntera.compara
#print axioms CodexBCartaEntera.par
#print axioms CodexBCartaEntera.traslada
#print axioms CodexBCartaEntera.misma
