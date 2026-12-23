import CodexBTransportaVeintiocho

/- Codex B · Una traslación en los bits del paso 16 transporta
   el recorrido completo hasta la llegada a 33279 y su salida. -/
namespace CodexBCopiaDelCamino
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBTextoDeUves CodexBProyeccionBinaria
open CodexBCuatroDescartes CodexBPrefijoDeOnce
open CodexBNudoDeV (En)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r s t u x y z w b : ℕ} {L : List Pieza} {d : Pieza}

def Par (x y b : ℕ) := Juntos (x%589824) (y%589824) ∧ iterar 16 x ≡ iterar 16 y [MOD 2^b]

def Esta (x : ℕ) := En (x%589824) x

theorem esta (p : En r x) : Esta x := ⟨by rw [p.2];exact p.1,rfl⟩

theorem menor (p : Par x y b) (h : t≤b) : Par x y t :=
  ⟨p.1,p.2.of_dvd (Nat.pow_dvd_pow _ h)⟩

theorem inverso (p : Par x y b) : Par y x b := ⟨simetria p.1,p.2.symm⟩

theorem sigue (p : enlace d x z) (q : Esta y) (g : Par x y (14*paso d+b)) :
    ∃ f w, enlace f y w ∧ paso f=paso d ∧ Esta w ∧ Par z w b := by
  cases d with
  | una r s =>
    rw [enlace] at p
    have a := g.1.2.1
    rw [p.1.2] at a
    obtain ⟨w,c,h⟩ := CodexBTransportaCatorce.transfiere (b:=b) p q
      (a.mp (CodexBTransportaCatorce.emisor p)) g.2
    have v := esta c.2.1
    exact ⟨.una _ _,w,c,rfl,v,copia (esta p.2.1) v (esquina h).1,(esquina h).2⟩
  | dos r s =>
    rw [enlace] at p
    obtain ⟨w,c,h⟩ := CodexBTransportaVeintiocho.transfiere (b:=b) p q g.2
    have v := esta c.2.1
    exact ⟨.dos _ _,w,c,rfl,v,copia (esta p.2.1) v (esquina h).1,(esquina h).2⟩

theorem llegada (p : Final x) (q : Esta y) (g : Par x y 42) : Final y := by
  obtain ⟨t,b,s,z,a,u,v⟩ := p
  obtain ⟨w,c,h⟩ := CodexBTransportaVeintiocho.transfiere (b:=14) u q g.2
  obtain ⟨j,d,_⟩ := CodexBTransportaCatorce.transfiere (b:=0) v c.2.1
    (CodexBTransportaCatorce.emisor v) (esquina h).2
  have f := g.1.2.2
  rw [u.1.2] at f
  exact ⟨_,_,_,_,f.mp a,c,d⟩

theorem prefijo (p : lee L x z) (q : Esta y) (g : Par x y (14*largo L+42)) (l : Debil L) :
    ∃ K w, lee K y w ∧ largo K=largo L ∧ Debil K ∧ Esta w ∧ Par z w 42 := by
  induction L generalizing x y with
  | nil =>
    rw [lee] at p
    subst z
    exact ⟨[],y,rfl,rfl,rfl,q,g⟩
  | cons d L ih =>
    obtain ⟨u,a,h⟩ : ∃ u, enlace d x u ∧ lee L u z := p
    obtain ⟨i,j⟩ := (paso_inicial a h).mp l
    rw [largo,mul_add,add_assoc] at g
    obtain ⟨f,v,c,e,t,k⟩ := sigue a q g
    obtain ⟨K,w,m,n,r,s,b⟩ := ih h t k j
    exact ⟨f::K,w,⟨v,c,m⟩,by rw [largo,largo,e,n],
      (paso_inicial c m).mpr ⟨g.1.1.mp i,r⟩,s,b⟩

theorem lleva (p : Camino x) (q : Esta y) (g : Par x y 98) : Camino y := by
  obtain ⟨z,L,h,i,j,a⟩ := p
  obtain ⟨K,w,l,m,n,r,s⟩ := prefijo h q (menor g (by omega)) j
  exact ⟨w,K,l,by omega,n,llegada a r s⟩

theorem iguales (p : Esta x) (q : Esta y) (g : Par x y 98) : Camino x ↔ Camino y :=
  ⟨fun h=>lleva h q g,fun h=>lleva h p (inverso g)⟩

end CodexBCopiaDelCamino
#print axioms CodexBCopiaDelCamino.sigue
#print axioms CodexBCopiaDelCamino.llegada
#print axioms CodexBCopiaDelCamino.prefijo
#print axioms CodexBCopiaDelCamino.iguales
