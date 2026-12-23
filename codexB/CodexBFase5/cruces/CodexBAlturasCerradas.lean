import CodexBCoordenadasEn45
import CodexBRetorno5947
import CodexBVueltaAtajo
import CodexBFraccionCiclo

/- Codex B · Una vuelta por el mapa certifica un retorno exacto de
   la órbita. Todos los retornos con su peso aparecen con enlaces
   cortos, incluso si para alcanzarlos hacen falta muchas ramas. -/
namespace CodexBAlturasCerradas
open Salidas (T iterar sumar)
open Reinicios (peso)
open IgualdadIdentitaria (Identicos identicos_trans)
open CodexBEncuentroDieciseis (viajero grande)
open CodexBCartografia
open CodexBCoordenadasEn45 (completa)
open CodexBEntrada (Repite fuga)
open CodexBVueltaAtajo (Vuelta)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z h w i j n : ℕ} {u v : Coordenadas}

theorem neutra (g : pista x x u) (a : u.1=0) : u=0 := by
  obtain ⟨i,j,_,rfl⟩ := g
  have : i=j := by simp only [Prod.fst_sub,marca] at a;omega
  rw [this,sub_self]

theorem retorno (g : pista x x u) (a : 0<u.1) :
    ∃ s h, 0<h ∧ iterar h (iterar s x)=iterar s x ∧ u=marca (iterar s x) h := by
  obtain ⟨i,j,e,rfl⟩ := g
  have v : j < i := by simp only [Prod.fst_sub,marca] at a;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le v.le
  rw [sumar] at e
  exact ⟨j,d,by omega,e,by rw [suma,add_sub_cancel_left]⟩

theorem positivo (p : viajero x) (a : 0<h) :
    mapa (ventana 45) x x (h,w) ↔ Vuelta x h w := by
  rw [completa p p le_rfl]
  constructor
  · intro g
    obtain ⟨s,d,l,e,f⟩ := retorno g (by simpa)
    simp only [marca,Prod.mk.injEq,Nat.cast_inj] at f
    rw [f.1,f.2]
    exact ⟨l,s,e,rfl⟩
  rintro ⟨_,s,e,f⟩
  refine ⟨s+h,s,by rw [sumar,e],?_⟩
  rw [suma,add_sub_cancel_left,marca,f]

theorem sin_circuito (p : viajero x) : ¬Repite x ↔
    ∀ u, mapa (ventana 45) x x u → u=0 := by
  rw [fuga]
  constructor
  · intro t u g
    obtain ⟨i,j,e,rfl⟩ := (completa p p le_rfl).mp g
    rw [show i=j from t e,sub_self]
  intro g i j e
  have h := g _ ((completa p p le_rfl).mpr
    (show pista x x (marca x i-marca x j) from ⟨i,j,e,rfl⟩))
  have r := congrArg Prod.fst h
  simp only [Prod.fst_sub,marca,Prod.fst_zero] at r
  omega

theorem unicas (p : viajero x) (a : ¬Repite x)
    (g : mapa (ventana 45) x y u) (f : mapa (ventana 45) x y v) : u=v := by
  obtain ⟨m,c⟩ := g
  obtain ⟨n,d⟩ := f
  exact sub_eq_zero.mp (by
    rw [sub_eq_add_neg]
    exact (sin_circuito p).mp a _ ⟨_,pega c (revierte d)⟩)

theorem igual_primero (x : ℕ) : Identicos x 1 ↔ ∃ a, iterar a x=1 := by
  rw [CodexBIdentidad.shortcut]
  refine ⟨?_,fun ⟨a,e⟩=>⟨a,0,by rw [iterar,e]⟩⟩
  rintro ⟨i,j,g⟩
  have h : iterar j 1=1 ∨ iterar j 1=2 := by
    clear g
    induction j with
    | zero => exact .inl (by rw [iterar])
    | succ j ih =>
      rw [CodexBVisita.paso]
      rcases ih with a|a <;> rw [a] <;> decide +kernel
  rcases h with e|e
  · exact ⟨i,g.trans e⟩
  exact ⟨i+1,by rw [CodexBVisita.paso,g,e];decide +kernel⟩

theorem dos_uno (p : viajero x) :
    mapa (ventana 45) x x (2,1) ↔ Identicos x 1 := by
  rw [igual_primero]
  have u := positivo (w:=1) p (by decide : 0<2)
  norm_num at u
  rw [u]
  constructor
  · rintro ⟨_,a,g,f⟩
    rcases (CodexBFraccionCiclo.corto _).mp ⟨g,f⟩ with q|q
    · exact ⟨a,q⟩
    exact ⟨a+1,by rw [CodexBVisita.paso,q];decide +kernel⟩
  rintro ⟨a,g⟩
  exact ⟨by decide,a,by rw [g];exact ⟨by decide +kernel,by decide +kernel⟩⟩

theorem desvia (p : viajero x) (a : mapa (ventana 45) x x u) :
    u.1=0 ↔ u=0 := ⟨fun h=>neutra ((completa p p le_rfl).mp a) h,by rintro rfl;decide +kernel⟩

end CodexBAlturasCerradas
#print axioms CodexBAlturasCerradas.positivo
#print axioms CodexBAlturasCerradas.sin_circuito
#print axioms CodexBAlturasCerradas.unicas
#print axioms CodexBAlturasCerradas.dos_uno
