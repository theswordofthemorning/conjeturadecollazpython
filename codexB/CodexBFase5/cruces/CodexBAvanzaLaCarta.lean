import CodexBPuntosDeLaCarta

/- Codex B · Un paso conserva un nombre, renovando su etiqueta.
   La consulta de enlaces funciona en los dos sentidos. -/
namespace CodexBAvanzaLaCarta
open Salidas (iterar T)
open CodexBVisita (paso)
open Reinicios (peso)
open CodexBCartaEntera (carta representa)
open CodexBPuntosDeLaCarta
open CodexBCartografia (anota marca enlace ventana)
open CodexBEncuentroDieciseis (viajero)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {D M x X y Y z Z i j s t : ℕ} {u : ℤ × ℤ}
set_option maxHeartbeats 2400000

theorem avanza (e : iterar j y = iterar i x) :
    iterar j (T y) = iterar (i+1) x := by
  rw [←show iterar (j+1) y = iterar j (T y) by rw [iterar],paso,e,paso]

theorem uno (h : carta D M x=carta D M X) (b : 2∣M)
    (p : Une D M x X y Y) (v : i<D) (w : j≤D) (e : iterar j y = iterar i x) :
    Une D M x X (T y) (T Y) ∧ y%2=Y%2 := by
  obtain ⟨a,f,r,t⟩ := representa v.le w e M
  have g := asigna h f p
  have F := g.cita
  rw [r,t] at F
  have c : y ≡ Y [MOD 2^j*M] := by rw [←t];exact f.resto.trans g.resto.symm
  have l := bit c b
  obtain ⟨A,q,R,S⟩ := representa (show i+1≤D by omega) w (avanza e) M
  obtain ⟨U,m⟩ := da h q
  have L : T y ≡ U [MOD 2^j*M] := by rw [←S];exact q.resto.trans m.resto.symm
  have G := m.cita
  rw [R,S] at G
  have f₁ := unica ((L.of_dvd (dvd_mul_right _ _)).symm.trans l.1) (G.trans (avanza F).symm)
  subst U
  exact ⟨⟨_,q,m⟩,l.2⟩

theorem pasos (h : carta D M x=carta D M X) (b : 2∣M)
    (p : Une D M x X y Y) (v : i+s≤D) (w : j≤D) (e : iterar j y = iterar i x) :
    Une D M x X (iterar s y) (iterar s Y) ∧ peso s y=peso s Y := by
  induction s generalizing i y Y with
  | zero => rw [iterar,iterar,peso,peso];exact ⟨p,rfl⟩
  | succ s f =>
    obtain ⟨q,r⟩ := uno h b p (by omega : i<D) w e
    have z := f q (show i+1+s≤D by omega) (avanza e)
    rw [iterar,iterar,peso,peso,r,z.2]
    exact ⟨z.1,rfl⟩

theorem fragmento (h : carta D M x=carta D M X) (b : 2∣M)
    (p : Une D M x X y Y) (a : Alcance i x y) (v : i+s≤D) :
    Une D M x X (iterar s y) (iterar s Y) ∧ peso s y=peso s Y := by
  obtain ⟨k,f,l,g,e⟩ := a
  exact pasos h b p (by omega : k+s≤D) (by omega) e

theorem marca_igual (h : carta D M x=carta D M X) (b : 2∣M)
    (p : Une D M x X y Y) (q : Une D M x X z Z)
    (a : Alcance i x y) (e : Alcance i x z) (v : i+s≤D) (w : i+t≤D) :
    anota y s z t u ↔ anota Y s Z t u := by
  obtain ⟨c,r⟩ := fragmento h b p a v
  obtain ⟨d,l⟩ := fragmento h b q e w
  rw [anota,anota,iguales h c d,marca,marca,marca,marca,r,l]

theorem mismos (p : Une D 589824 x X y Y) : viajero y ↔ viajero Y := by
  unfold viajero
  rw [show y%589824=Y%589824 from etiqueta p]

theorem mismo_enlace (h : carta D 589824 x=carta D 589824 X)
    (p : Une D 589824 x X y Y) (q : Une D 589824 x X z Z)
    (a : Alcance i x y) (e : Alcance i x z) (v : i+45≤D) :
    enlace (ventana 45) y z u ↔ enlace (ventana 45) Y Z u := by
  rw [enlace,enlace,mismos p,mismos q]
  unfold ventana
  constructor
  · rintro ⟨A,B,s,t,l,g,c⟩
    exact ⟨A,B,s,t,l,g,(marca_igual h (by decide) p q a e (by omega) (by omega)).mp c⟩
  rintro ⟨A,B,s,t,l,g,c⟩
  exact ⟨A,B,s,t,l,g,(marca_igual h (by decide) p q a e (by omega) (by omega)).mpr c⟩

end CodexBAvanzaLaCarta
#print axioms CodexBAvanzaLaCarta.uno
#print axioms CodexBAvanzaLaCarta.pasos
#print axioms CodexBAvanzaLaCarta.marca_igual
#print axioms CodexBAvanzaLaCarta.mismos
#print axioms CodexBAvanzaLaCarta.mismo_enlace
